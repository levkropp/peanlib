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
v n6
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
v n7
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
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
s 25
= 24 103
imp 104 9
all 105
imp 106 9
imp 107 69
all 108
all 109
v n5
* 32 111
s 112
+ 113 3
s 75
* 115 5
s 116
= 114 117
imp 118 9
all 119
imp 120 9
* 3 117
+ 122 112
= 13 123
imp 124 9
all 125
imp 126 9
imp 127 9
imp 121 128
imp 129 9
imp 130 9
imp 110 131
imp 132 9
imp 133 9
imp 22 134
imp 135 9
imp 136 9
all 137
imp 138 9
imp 139 9
all 140
imp 141 9
imp 102 142
all 143
all 144
all 145"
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
s 51
+ 758 1
* 51 5
s 760
= 759 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 51
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
* 5 519
s 775
+ 776 1
s 168
* 778 112
s 779
= 777 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 775
= 127 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
imp 325 793
imp 683 794
all 795
all 796
imp 679 89
imp 797 798
imp 799 89
imp 800 89
imp 774 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
hyp
s 519
= 169 810
imp 811 89
all 812
imp 813 89
* 5 690
s 815
+ 816 1
= 817 780
imp 818 89
all 819
imp 820 89
+ 785 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 325 829
imp 814 830
all 831
all 832
* 127 512
s 834
+ 835 1
s 563
* 837 5
s 838
= 836 839
imp 840 89
all 841
imp 842 89
* 1 839
+ 844 834
= 17 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
imp 852 89
imp 833 853
imp 854 89
imp 855 89
imp 774 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
imp 863 89
s 690
= 169 865
imp 866 89
all 867
imp 868 89
* 5 723
s 870
+ 871 1
= 872 780
imp 873 89
all 874
imp 875 89
+ 785 870
= 127 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 876 882
imp 883 89
imp 325 884
imp 869 885
all 886
all 887
* 364 519
s 889
+ 890 1
s 512
s 892
* 893 5
s 894
= 891 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 889
= 17 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
imp 908 89
imp 888 909
imp 910 89
imp 911 89
imp 774 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
= 7 381
imp 921 89
all 922
imp 923 89
* 1 381
+ 925 5
= 512 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 924 931
imp 932 89
imp 933 325
imp 869 934
all 935
all 936
imp 937 89
imp 908 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
s 810
* 946 5
s 947
= 665 948
imp 949 89
all 950
imp 951 89
* 1 948
+ 953 112
= 17 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
s 723
= 169 962
imp 963 89
all 964
imp 965 89
imp 528 325
imp 966 967
all 968
all 969
imp 970 89
imp 961 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
* 17 127
= 723 692
imp 981 89
all 982
imp 983 89
imp 984 89
imp 689 985
imp 986 89
imp 987 325
imp 683 988
all 989
all 990
imp 991 89
imp 679 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
all 1000
all 1001
spec 715 5 809
spec 1002 1 1003
spec 713 283 1004
spec 979 980 1005
v n10
* 5 1007
s 1008
+ 1009 1
= 1010 780
imp 1011 89
all 1012
imp 1013 89
+ 785 1008
= 127 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
imp 325 1022
imp 966 1023
all 1024
all 1025
* 512 690
s 1027
+ 1028 1
= 1029 948
imp 1030 89
all 1031
imp 1032 89
+ 953 1027
= 17 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 1041 89
imp 1026 1042
imp 1043 89
imp 1044 89
imp 774 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
s 1007
= 169 1054
imp 1055 89
all 1056
imp 1057 89
v n11
* 5 1059
s 1060
+ 1061 1
= 1062 780
imp 1063 89
all 1064
imp 1065 89
+ 785 1060
= 127 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1066 1072
imp 1073 89
imp 325 1074
imp 1058 1075
all 1076
all 1077
* 519 723
s 1079
+ 1080 1
s 865
* 1082 5
s 1083
= 1081 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 1079
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1078 1098
imp 1099 89
imp 1100 89
imp 774 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
= 112 767
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 765 1114
imp 1115 89
= 364 318
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 307 1121
imp 1122 89
= 364 1015
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1014 1128
imp 1129 89
imp 1123 1130
imp 966 1131
all 1132
all 1133
= 112 1034
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1033 1139
imp 1140 89
imp 1141 89
imp 1134 1142
imp 1143 89
imp 1144 89
imp 1116 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
spec 1107 5 809
spec 1148 1 809
* 51 112
s 1153
= 759 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 51
= 127 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
= 216 892
imp 1168 89
all 1169
imp 1170 89
= 216 810
imp 1172 89
all 1173
imp 1174 89
* 51 127
s 1176
= 7 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 5
= 364 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
* 51 17
s 1191
= 7 1192
imp 1193 89
all 1194
imp 1195 89
* 1 1192
+ 1197 5
= 112 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1196 1203
imp 1204 89
imp 1190 1205
imp 1175 1206
spec 936 0 809
spec 1207 51 1208
spec 220 364 809
mp 1171 1209 1210
mp 1167 1211 809
mp 774 809 1212
= 5 519
imp 1214 89
= 169 690
imp 1216 89
all 1217
imp 1218 89
* 778 364
s 1220
= 872 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 870
= 512 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
+ 778 1
= 1235 865
imp 1236 89
all 1237
imp 1238 89
s 283
+ 1240 1
= 1241 962
imp 1242 89
all 1243
imp 1244 89
* 1240 512
s 1246
= 7 1247
imp 1248 89
all 1249
imp 1250 89
* 1 1247
+ 1252 5
= 519 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1251 1258
imp 1259 89
* 1240 127
s 1261
= 7 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 5
= 364 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
imp 1260 1275
imp 1245 1276
* 1 690
imp 699 933
imp 1058 1279
all 1280
spec 1281 6 809
spec 1277 1278 1282
= 665 5
imp 1284 89
all 1285
imp 1286 89
= 1241 6
imp 1288 89
all 1289
imp 1290 89
imp 1287 1291
spec 175 6 809
spec 1292 519 1293
mp 1219 1294 809
mp 1239 1283 1295
= 665 723
imp 1297 89
all 1298
imp 1299 89
* 283 512
s 1301
= 7 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 5
= 519 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
= 1010 1247
imp 1316 89
all 1317
imp 1318 89
+ 1252 1008
= 519 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 1315 1327
imp 1300 1328
= 169 1007
imp 1330 89
all 1331
imp 1332 89
* 778 519
s 1334
= 1062 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 1060
= 690 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 699 1348
imp 1333 1349
all 1350
spec 1351 5 809
spec 1329 1 1352
mp 1219 1353 809
all 1281
s 1059
= 169 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 733
all 1361
all 1362
= 665 962
imp 1364 89
all 1365
imp 1366 89
imp 624 1315
imp 1367 1368
imp 1363 1369
v n12
s 1371
= 169 1372
imp 1373 89
all 1374
imp 1375 89
* 168 723
s 1377
= 7 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 5
= 1007 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
imp 1391 699
imp 1376 1392
all 1393
all 1394
imp 933 699
imp 1058 1396
imp 1395 1397
all 1398
* 168 1007
s 1400
= 7 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 5
= 1059 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
imp 1414 732
imp 511 1415
all 1416
all 1417
imp 528 732
imp 740 1419
imp 1418 1420
all 1421
all 1422
* 168 1059
s 1424
= 7 1425
imp 1426 89
all 1427
imp 1428 89
* 1 1425
+ 1430 5
= 1371 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
= 1007 521
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 518 1443
imp 1444 89
imp 1438 1445
imp 511 1446
all 1447
all 1448
= 690 643
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 641 1454
imp 1455 89
imp 1456 1391
imp 740 1457
imp 1449 1458
all 1459
all 1460
all 1461
* 168 1371
s 1463
= 7 1464
imp 1465 89
all 1466
imp 1467 89
v n13
* 1 1464
+ 1470 5
= 1469 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1468 1476
imp 1477 89
imp 1478 528
imp 511 1479
all 1480
all 1481
imp 747 1414
imp 740 1483
imp 1482 1484
all 1485
all 1486
all 1487
all 1488
v n14
= 1490 725
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 722 1495
imp 1496 89
imp 1497 528
imp 511 1498
all 1499
all 1500
= 1371 521
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 518 1506
imp 1507 89
imp 747 1508
imp 740 1509
imp 1501 1510
all 1511
all 1512
all 1513
all 1514
all 1515
spec 756 364 809
spec 1516 127 1517
spec 1489 112 1518
spec 1462 17 1519
spec 1423 810 1520
spec 1399 5 1521
spec 1370 1 1522
mp 1355 1523 809
mp 869 1524 809
mp 325 1525 809
mp 933 1354 1526
mp 1234 1296 1527
intro 1528
= 25 690
imp 1530 89
all 1531
imp 1532 89
= 17 1
imp 1534 89
imp 1535 1287
imp 121 1536
spec 210 5 809
spec 1537 519 1538
= 665 6
imp 1540 89
all 1541
imp 1542 89
imp 1543 121
spec 252 5 809
spec 1544 519 1545
mp 869 1546 809
mp 1533 1539 1547
mp 1215 1548 809
mp 1219 1529 1549
mp 884 809 1550
intro 1551
* 17 1007
s 1553
+ 1554 1
s 6
* 1556 127
s 1557
= 1555 1558
imp 1559 89
all 1560
imp 1561 89
* 1 1558
+ 1563 1553
= 364 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1562 1569
imp 1570 89
= 1 17
refl 5
law 1573
subst 1572 5 519 809 1574
s 962
* 1576 127
s 1577
= 1010 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 1008
= 364 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
* 865 112
s 1592
= 7 1593
imp 1594 89
all 1595
imp 1596 89
* 1 1593
+ 1598 5
= 127 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1597 1604
imp 1605 89
+ 810 1
= 1607 1593
imp 1608 89
all 1609
imp 1610 89
+ 1598 519
= 127 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
+ 865 1
* 962 127
s 1621
= 1620 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 690
= 364 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
= 7 1622
imp 1636 89
all 1637
imp 1638 89
+ 1627 5
= 364 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1639 1645
imp 1646 89
= 519 1
imp 1647 1648
imp 1635 1649
* 1054 364
s 1651
= 169 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 17
= 512 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
= 7 1652
imp 1666 89
all 1667
imp 1668 89
+ 1657 5
= 512 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1669 1675
imp 1676 89
imp 1677 104
imp 1665 1678
all 1679
= 169 1302
imp 1681 89
all 1682
imp 1683 89
+ 1307 17
= 519 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1684 1690
imp 1691 89
imp 1315 104
imp 1692 1693
all 1694
all 1695
= 690 462
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 460 1701
imp 1702 89
= 690 617
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 616 1708
imp 1709 89
imp 1710 104
imp 1703 1711
all 1712
all 1713
all 1714
spec 630 112 809
spec 1715 17 1716
spec 1696 519 1717
spec 1680 512 1718
spec 1650 1 1719
* 865 364
s 1721
= 1607 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 519
= 512 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
= 1620 865
imp 1736 89
all 1737
imp 1738 89
+ 962 1
= 1740 962
imp 1741 89
all 1742
imp 1743 89
* 962 512
s 1745
= 7 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 5
= 519 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 1647
imp 1744 1760
spec 1281 519 809
spec 1761 512 1762
spec 92 810 809
mp 1739 1763 1764
mp 1735 1765 809
mp 1619 1720 1766
= 169 425
imp 1768 89
all 1769
imp 1770 89
* 1 425
+ 1772 17
= 364 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
subst 1780 5 519 809 809
mp 1606 1767 1781
subst 1591 512 1 1782 809
subst 1571 519 5 1575 1783
mp 884 809 1784
intro 1785
mp 1215 1552 1786
intro 1787
dne 1788
intro 1789
intro 1790
gen 1791
gen 1792
mp 888 809 1793
mp 908 1794 809
intro 1795
mp 911 1213 1796
intro 1797
mp 914 1152 1798
intro 1799
mp 1150 1151 1800
intro 1801
intro 1802
mp 937 809 809
intro 1804
intro 1805
mp 939 809 1806
intro 1807
dne 1808
mp 937 1803 1809
intro 1810
mp 908 809 809
intro 1812
intro 1813
mp 939 809 1814
intro 1815
dne 1816
mp 908 1811 1817
intro 1818
mp 940 1819 809
mp 1109 809 1820
intro 1821
gen 1822
mp 942 809 1823
intro 1824
dne 1825
mp 1053 809 1826
intro 1827
gen 1828
mp 945 1006 1829
intro 1830
dne 1831
intro 1832
mp 679 809 809
intro 1834
intro 1835
mp 799 809 1836
intro 1837
dne 1838
mp 679 1833 1839
intro 1840
mp 797 809 809
intro 1842
intro 1843
mp 799 809 1844
intro 1845
dne 1846
mp 797 1841 1847
intro 1848
mp 800 809 809
intro 1850
intro 1851
mp 802 809 1852
intro 1853
dne 1854
mp 800 1849 1855
intro 1856
mp 774 809 809
intro 1858
intro 1859
mp 802 809 1860
intro 1861
dne 1862
mp 774 1857 1863
intro 1864
mp 803 1865 809
mp 920 809 1866
intro 1867
gen 1868
mp 805 809 1869
intro 1870
dne 1871
mp 864 809 1872
intro 1873
gen 1874
mp 808 809 1875
intro 1876
dne 1877
intro 1878
gen 1879
gen 1880
gen 1881
intro 1882
* 283 519
s 1884
= 7 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 5
= 690 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
imp 1898 89
all 1899
imp 732 89
all 1901
imp 1902 89
= 1007 318
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 307 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
all 1913
spec 335 512 809
spec 1914 364 1915
spec 1903 5 1916
= 169 1885
imp 1918 89
all 1919
imp 1920 89
+ 1890 17
= 690 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1921 1927
imp 1928 89
* 561 690
s 1930
= 7 1931
imp 1932 89
all 1933
imp 1934 89
* 1 1931
+ 1936 5
= 723 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1935 1942
imp 1943 89
= 169 384
imp 1945 89
all 1946
imp 1947 89
* 1 384
+ 1949 17
= 512 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
= 7 384
imp 1958 89
all 1959
imp 1960 89
+ 1949 5
= 512 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1961 1967
imp 1968 89
* 561 512
s 1970
= 169 1971
imp 1972 89
all 1973
imp 1974 89
* 1 1971
+ 1976 17
= 519 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1975 1982
imp 1983 89
= 7 1971
imp 1985 89
all 1986
imp 1987 89
+ 1976 5
= 519 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1988 1994
imp 1995 89
imp 1996 104
imp 1984 1997
* 563 519
s 1999
= 169 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 17
= 690 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
= 7 2000
imp 2014 89
all 2015
imp 2016 89
+ 2005 5
= 690 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2024 89
imp 2025 104
imp 2013 2026
all 2027
* 283 690
s 2029
= 169 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 17
= 723 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
= 7 2030
imp 2044 89
all 2045
imp 2046 89
+ 2035 5
= 723 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
imp 2055 104
imp 2043 2056
all 2057
all 2058
= 1007 462
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 460 2064
imp 2065 89
= 1007 617
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 616 2071
imp 2072 89
imp 2073 104
imp 2066 2074
all 2075
all 2076
all 2077
spec 630 364 809
spec 2078 127 2079
spec 2059 17 2080
spec 2028 1 2081
spec 1998 5 2082
= 665 127
imp 2084 89
all 2085
imp 2086 89
= 562 364
imp 2088 89
all 2089
imp 2090 89
imp 1944 1996
imp 2091 2092
imp 683 1392
all 2094
spec 2095 17 809
spec 2093 1 2096
mp 2087 2097 809
mp 1898 2098 809
mp 1969 2083 2099
mp 1957 2100 809
subst 1944 1 5 2101 809
mp 1929 809 2102
intro 2103
gen 2104
mp 1900 1917 2105
intro 2106
dne 2107
intro 2108
intro 2109
intro 2110
gen 2111
gen 2112
gen 2113
gen 2114
gen 2115
gen 2116
gen 2117
mp 757 1883 2118
intro 2119
imp 363 268
imp 229 2121
all 2122
+ 364 17
+ 2124 1
= 2125 5
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2123 2130
imp 2131 89
imp 2132 89
imp 229 2133
imp 2134 89
imp 2135 89
all 2136
+ 512 112
+ 2138 1
= 2139 5
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 271 2144
imp 2145 89
imp 2146 89
imp 229 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
spec 281 113 809
spec 2152 5 2153
* 563 5
s 2155
= 562 2156
imp 2157 89
all 2158
imp 2159 89
* 1 2156
+ 2161 127
= 17 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2160 2167
imp 2168 89
= 169 519
imp 2170 89
all 2171
imp 2172 89
imp 732 325
imp 2173 2174
all 2175
all 2176
imp 2177 89
imp 2169 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 699 650
imp 683 2187
all 2188
all 2189
imp 2190 89
all 2191
+ 364 1
= 2193 5
imp 2194 89
all 2195
imp 2196 89
= 8 364
imp 2198 89
all 2199
imp 2200 89
imp 2201 268
imp 229 2202
all 2203
+ 512 1
= 2205 5
imp 2206 89
all 2207
imp 2208 89
imp 732 650
imp 2173 2210
all 2211
all 2212
imp 2213 89
all 2214
imp 2215 89
imp 2209 2216
imp 2204 2217
imp 229 2218
+ 519 1
= 2220 5
imp 2221 89
all 2222
imp 2223 89
imp 1391 650
imp 511 2225
all 2226
all 2227
imp 2228 89
all 2229
imp 2230 89
imp 2224 2231
imp 271 2232
imp 229 2233
all 2234
+ 690 1
= 2236 5
imp 2237 89
all 2238
imp 2239 89
= 1059 521
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 518 2245
imp 2246 89
imp 2247 650
imp 511 2248
all 2249
all 2250
imp 2251 89
all 2252
imp 2253 89
imp 2240 2254
imp 271 2255
imp 229 2256
all 2257
all 2258
spec 663 127 809
spec 2259 112 2260
spec 2235 17 2261
spec 2219 1 2262
mp 229 2263 809
mp 2123 2264 809
= 2193 2124
imp 2266 89
all 2267
imp 2268 89
= 2205 2138
imp 2270 89
all 2271
imp 2272 89
imp 2143 2209
imp 2273 2274
= 2220 17
imp 2276 89
all 2277
imp 2278 89
imp 108 2224
imp 2279 2280
all 2281
+ 127 5
spec 125 127 809
spec 2282 2283 2284
spec 2275 1 2285
= 2283 2283
spec 2267 5 809
refl 2283
law 2289
mp 2287 2288 2290
intro 2291
mp 2269 2286 2292
mp 2129 2293 809
mp 2197 2265 2294
+ 563 1
* 892 5
s 2297
= 2296 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 364
= 17 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
imp 1391 325
imp 1219 2312
all 2313
all 2314
imp 2315 89
imp 2311 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
* 563 112
s 2325
= 562 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 127
= 5 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
= 127 926
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 924 2344
imp 2345 89
= 112 926
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 924 2351
imp 2352 89
imp 2346 2353
imp 2173 2354
all 2355
all 2356
imp 2357 89
imp 2339 2358
imp 2359 89
imp 2360 89
all 2361
imp 2201 416
imp 229 2363
all 2364
= 8 512
imp 2366 89
all 2367
imp 2368 89
imp 2369 497
imp 229 2370
all 2371
* 892 127
s 2373
= 169 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 17
= 5 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
= 364 521
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 518 2392
imp 2393 89
imp 2394 535
imp 1219 2395
all 2396
all 2397
imp 2398 89
imp 2387 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 264 2404
imp 2372 2405
imp 493 2406
imp 264 368
imp 229 2408
all 2409
= 5 1950
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 1948 2415
imp 2416 89
= 512 692
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 689 2422
imp 2423 89
= 112 692
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 689 2429
imp 2430 89
imp 2424 2431
imp 511 2432
all 2433
all 2434
imp 2435 89
imp 2417 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 363 2441
imp 2410 2442
imp 359 2443
all 2444
spec 551 1 809
spec 550 5 2446
spec 2445 112 2447
spec 2407 17 2448
mp 225 2449 809
mp 2365 2450 809
= 2139 17
imp 2452 89
all 2453
imp 2454 89
= 113 2138
imp 2456 89
all 2457
imp 2458 89
+ 519 127
= 128 2460
imp 2461 89
all 2462
imp 2463 89
+ 2460 1
= 2465 5
imp 2466 89
all 2467
imp 2468 89
imp 2469 635
imp 2464 2470
= 2193 17
imp 2472 89
all 2473
imp 2474 89
imp 108 2197
imp 2475 2476
all 2477
spec 125 17 809
spec 2478 2124 2479
spec 2471 5 2480
+ 17 364
= 2482 2124
spec 2457 364 809
+ 1 112
= 113 2485
spec 15 17 809
spec 2486 364 2487
mp 2483 2484 2488
intro 2489
mp 2459 2481 2490
mp 2455 2491 809
mp 117 2451 2492
+ 892 1
* 810 5
s 2495
= 2494 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 512
= 17 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
= 169 723
imp 2510 89
all 2511
imp 2512 89
imp 1414 325
imp 2513 2514
all 2515
all 2516
imp 2517 89
imp 2509 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
spec 2524 1 809
imp 732 2353
imp 2173 2528
all 2529
all 2530
imp 2531 89
imp 2339 2532
imp 2533 89
spec 2319 17 809
mp 2339 809 809
= 665 690
imp 2537 89
all 2538
imp 2539 89
= 364 1308
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 1306 2545
imp 2546 89
= 127 1308
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 1306 2552
imp 2553 89
imp 2547 2554
imp 2540 2555
= 364 692
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 689 2561
imp 2562 89
imp 2424 2563
imp 2513 2564
all 2565
spec 2566 5 809
spec 2556 1 2567
mp 2173 2568 809
* 283 723
s 2570
= 7 2571
imp 2572 89
all 2573
imp 2574 89
* 1 2571
+ 2576 5
= 1007 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2575 2582
imp 2583 89
imp 2584 2547
imp 2540 2585
imp 1414 2424
imp 2513 2587
all 2588
spec 2589 5 809
spec 2586 1 2590
mp 2173 2591 809
mp 732 2592 809
mp 2346 2569 2593
intro 2594
intro 2595
gen 2596
gen 2597
mp 2531 2536 2598
intro 2599
mp 2534 2535 2600
intro 2601
mp 2321 2527 2602
intro 2603
intro 2604
mp 2357 809 809
intro 2606
intro 2607
mp 2359 809 2608
intro 2609
dne 2610
mp 2357 2605 2611
intro 2612
intro 2536
intro 2614
mp 2359 809 2615
intro 2616
dne 2617
mp 2339 2613 2618
intro 2619
mp 2360 2620 809
mp 2526 809 2621
intro 2622
gen 2623
mp 2362 2493 2624
intro 2625
dne 2626
mp 2324 809 2627
intro 2628
gen 2629
mp 2192 2295 2630
intro 2631
dne 2632
intro 2633
mp 2129 809 809
intro 2635
intro 2636
mp 2131 809 2637
intro 2638
dne 2639
mp 2129 2634 2640
intro 2641
mp 2123 809 809
intro 2643
intro 2644
mp 2131 809 2645
intro 2646
dne 2647
mp 2123 2642 2648
intro 2649
mp 2132 809 809
intro 2651
intro 2652
mp 2134 809 2653
intro 2654
dne 2655
mp 2132 2650 2656
intro 2657
mp 229 809 809
intro 2659
intro 2660
mp 2134 809 2661
intro 2662
dne 2663
mp 229 2658 2664
intro 2665
mp 2135 2666 809
mp 2186 809 2667
intro 2668
gen 2669
mp 2137 2154 2670
intro 2671
dne 2672
gen 2673
gen 2674
gen 2675
gen 2676
mp 716 2120 2677
intro 2678
= 169 127
imp 2680 89
all 2681
imp 2682 89
imp 699 2353
imp 2683 2684
all 2685
all 2686
imp 2687 89
all 2688
imp 2689 89
imp 264 2690
all 2691
= 25 17
imp 2693 89
all 2694
imp 2695 89
spec 2691 5 809
spec 92 5 809
mp 2696 2697 2698
intro 2699
= 169 561
imp 2701 89
all 2702
imp 2703 89
imp 2704 2684
all 2705
all 2706
imp 2707 89
all 2708
imp 2709 89
imp 423 2710
imp 2691 2711
all 2712
= 2 17
imp 2714 89
all 2715
imp 2716 89
= 169 0
imp 2718 89
all 2719
imp 2720 89
imp 2721 651
all 2722
all 2723
imp 2724 89
all 2725
imp 2726 89
imp 2717 2727
ind 2691
= 0 318
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 307 2734
imp 2735 89
imp 933 2736
imp 2721 2737
all 2738
all 2739
spec 2725 0 809
= 169 17
imp 2742 89
all 2743
imp 2744 89
spec 181 5 809
= 665 0
imp 2747 89
all 2748
imp 2749 89
imp 97 1287
imp 2750 2751
= 562 17
imp 2753 89
all 2754
imp 2755 89
= 562 5
imp 2757 89
all 2758
imp 2759 89
imp 108 2760
imp 2756 2761
all 2762
spec 125 6 809
spec 2763 0 2764
spec 2752 5 2765
mp 2721 2766 809
spec 97 5 809
mp 2717 2767 2768
mp 2745 2746 2769
intro 2770
dne 2771
intro 2772
intro 2773
gen 2774
gen 2775
mp 2740 2741 2776
intro 2777
intro 2778
mp 2728 2729 2779
mp 264 809 809
= 169 563
imp 2782 89
all 2783
imp 2784 89
imp 732 535
imp 2785 2786
all 2787
all 2788
imp 2789 89
all 2790
imp 2791 89
imp 1315 89
all 2793
imp 699 89
all 2795
imp 2796 89
= 723 318
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 307 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
all 2807
spec 335 364 809
spec 2808 127 2809
spec 2797 5 2810
= 169 892
imp 2812 89
all 2813
imp 2814 89
imp 1391 2431
imp 2815 2816
all 2817
all 2818
imp 2819 89
all 2820
imp 2821 89
* 561 364
s 2823
= 169 2824
imp 2825 89
all 2826
imp 2827 89
* 1 2824
+ 2829 17
= 5 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2828 2835
imp 2836 89
imp 2563 2431
imp 683 2838
all 2839
all 2840
imp 2841 89
imp 2837 2842
imp 2843 89
imp 2844 89
all 2845
= 216 364
imp 2847 89
all 2848
imp 2849 89
= 59 512
imp 2851 89
all 2852
imp 2853 89
imp 2201 2854
imp 229 2855
all 2856
* 563 512
s 2858
= 169 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 17
= 5 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
= 512 725
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 722 2877
imp 2878 89
= 112 725
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 722 2884
imp 2885 89
imp 2879 2886
imp 2173 2887
all 2888
all 2889
imp 2890 89
imp 2872 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2201 2896
imp 2857 2897
imp 2850 2898
= 216 512
imp 2900 89
all 2901
imp 2902 89
= 59 519
imp 2904 89
all 2905
imp 2906 89
imp 264 2907
imp 229 2908
all 2909
= 5 1922
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 1921 2915
imp 2916 89
= 519 1384
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 1382 2922
imp 2923 89
= 112 1384
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 1382 2929
imp 2930 89
imp 2924 2931
imp 511 2932
all 2933
all 2934
imp 2935 89
imp 2917 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2369 2941
imp 2910 2942
imp 2903 2943
all 2944
= 690 521
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 518 2950
imp 2951 89
imp 2952 535
imp 511 2953
all 2954
all 2955
imp 2956 89
imp 507 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 264 2962
imp 500 2963
imp 493 2964
all 2965
all 2966
spec 551 5 809
spec 2967 112 2968
spec 2945 17 2969
spec 2899 1 2970
mp 359 2971 809
= 8 519
imp 2973 89
all 2974
imp 2975 89
imp 2976 2854
imp 229 2977
spec 2978 1 809
mp 229 2979 809
= 128 512
imp 2981 89
all 2982
imp 2983 89
= 25 364
imp 2985 89
all 2986
imp 2987 89
imp 2197 108
imp 2988 2989
spec 125 1 809
spec 124 112 2991
spec 2990 364 2992
mp 363 2993 809
mp 2984 2994 809
mp 2369 2980 2995
intro 2996
intro 2997
gen 2998
mp 371 2972 2999
= 2220 127
imp 3001 89
all 3002
imp 3003 89
imp 2240 108
imp 1533 3005
spec 124 512 2991
spec 3006 112 3007
* 561 519
s 3009
= 7 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 5
= 690 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
= 8 690
imp 3024 89
all 3025
imp 3026 89
imp 3023 3027
= 8 723
imp 3029 89
all 3030
imp 3031 89
imp 732 3032
all 3033
= 8 1007
imp 3035 89
all 3036
imp 3037 89
imp 1910 3038
all 3039
all 3040
spec 556 512 809
spec 3041 364 3042
spec 3034 17 3043
spec 3028 1 3044
mp 1315 3045 809
mp 2976 3008 3046
mp 3004 3047 809
mp 363 3000 3048
imp 1414 2886
imp 814 3050
all 3051
all 3052
imp 3053 89
all 3054
imp 3055 89
spec 3054 1 809
= 5 364
imp 3058 89
= 665 519
imp 3060 89
all 3061
imp 3062 89
= 512 2048
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 2047 3068
imp 3069 89
= 127 2048
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 2047 3075
imp 3076 89
imp 3070 3077
imp 3063 3078
= 364 1384
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 1382 3084
imp 3085 89
imp 2924 3086
imp 1219 3087
all 3088
spec 3089 5 809
spec 3079 1 3090
mp 683 3091 809
* 283 1007
s 3093
= 7 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 5
= 1059 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
imp 3107 3070
imp 3063 3108
imp 1438 2924
imp 1219 3110
all 3111
spec 3112 5 809
spec 3109 1 3113
mp 683 3114 809
mp 1391 3115 809
mp 2563 3092 3116
intro 3117
= 25 512
imp 3119 89
all 3120
imp 3121 89
spec 1537 364 1538
spec 1544 364 1545
mp 2815 3124 809
mp 3122 3123 3125
mp 3059 3126 809
mp 683 3118 3127
mp 2431 809 3128
intro 3129
* 6 690
s 3131
= 169 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 17
= 127 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
subst 1572 5 364 809 1574
* 892 723
s 3147
= 7 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 5
= 1007 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
* 810 690
s 3162
= 7 3163
imp 3164 89
all 3165
imp 3166 89
* 1 3163
+ 3168 5
= 127 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3167 3174
imp 3175 89
= 562 3148
imp 3177 89
all 3178
imp 3179 89
+ 3153 127
= 1007 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3180 3186
imp 3187 89
* 810 1007
s 3189
= 2296 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 364
= 1059 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
= 7 3190
imp 3204 89
all 3205
imp 3206 89
+ 3195 5
= 1059 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
= 127 1
imp 3215 3216
imp 3203 3217
* 865 1059
s 3219
= 169 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 17
= 1371 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
= 7 3220
imp 3234 89
all 3235
imp 3236 89
+ 3225 5
= 1371 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3237 3243
imp 3244 89
imp 3245 104
imp 3233 3246
all 3247
* 283 1371
s 3249
= 169 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 17
= 1469 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
= 7 3250
imp 3264 89
all 3265
imp 3266 89
+ 3255 5
= 1469 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3267 3273
imp 3274 89
imp 3275 104
imp 3263 3276
all 3277
all 3278
= 1490 462
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 460 3284
imp 3285 89
= 1490 617
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 616 3291
imp 3292 89
imp 3293 104
imp 3286 3294
all 3295
all 3296
all 3297
spec 630 723 809
spec 3298 690 3299
spec 3279 364 3300
spec 3248 112 3301
spec 3218 1 3302
mp 3188 3303 809
mp 3161 3304 809
subst 3176 112 1 3305 809
intro 3306
* 6 1007
s 3308
= 169 3309
imp 3310 89
all 3311
imp 3312 89
* 1 3309
+ 3314 17
= 1059 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3313 3320
imp 3321 89
= 1 512
refl 364
law 3324
subst 3323 364 5 3146 3325
subst 3322 5 364 3326 809
mp 3161 3307 3327
subst 3145 364 5 3146 3328
mp 2431 809 3329
intro 3330
mp 3059 3130 3331
intro 3332
dne 3333
intro 3334
intro 3335
gen 3336
gen 3337
mp 2819 3057 3338
intro 3339
intro 3340
mp 2841 809 809
intro 3342
intro 3343
mp 2843 809 3344
intro 3345
dne 3346
mp 2841 3341 3347
intro 3348
mp 2837 809 809
intro 3350
intro 3351
mp 2843 809 3352
intro 3353
dne 3354
mp 2837 3349 3355
intro 3356
mp 2844 3357 809
mp 3056 809 3358
intro 3359
gen 3360
mp 2846 3049 3361
intro 3362
dne 3363
mp 2822 809 3364
intro 3365
gen 3366
mp 2794 2811 3367
intro 3368
dne 3369
mp 2792 809 3370
intro 3371
gen 3372
mp 2689 2781 3373
intro 3374
dne 3375
intro 3376
= 25 168
imp 3378 89
all 3379
imp 3380 89
imp 186 108
imp 3381 3382
spec 124 193 2991
spec 3383 17 3384
spec 102 1 809
mp 102 3385 3386
mp 423 3387 809
mp 264 3377 3388
intro 3389
intro 3390
gen 3391
mp 2713 2780 3392
mp 2692 2700 3393
intro 3394
intro 3395
intro 3396
gen 3397
gen 3398
gen 3399
gen 3400
mp 664 2679 3401
intro 3402
+ 470 5
= 3404 364
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 616 3409
imp 3410 89
+ 470 17
= 3412 364
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 460 3417
imp 3418 89
= 665 2824
imp 3420 89
all 3421
imp 3422 89
* 2824 1
+ 3424 112
= 3425 512
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3423 3430
imp 3431 89
= 7 2824
imp 3433 89
all 3434
imp 3435 89
+ 3424 5
= 3437 512
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3436 3442
imp 3443 89
imp 3444 1534
imp 3432 3445
* 2859 1
+ 3447 17
= 3448 519
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 2863 3453
imp 3454 89
= 7 2859
imp 3456 89
all 3457
imp 3458 89
+ 3447 5
= 3460 519
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
imp 3467 104
imp 3455 3468
all 3469
= 587 690
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 586 3475
imp 3476 89
= 289 690
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 287 3482
imp 3483 89
imp 3484 104
imp 3477 3485
all 3486
all 3487
spec 606 127 809
spec 3488 302 3489
spec 3470 5 3490
spec 3446 1 3491
+ 2829 5
= 512 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3436 3498
imp 3499 89
imp 3500 3444
* 514 1
+ 3502 5
= 3503 519
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 518 3508
imp 3509 89
imp 528 3510
all 3511
= 690 318
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 307 3517
imp 3518 89
= 309 690
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 307 3524
imp 3525 89
imp 3519 3526
all 3527
all 3528
spec 611 127 809
spec 3529 112 3530
spec 3512 17 3531
spec 3501 5 3532
mp 469 3533 809
mp 3419 3492 3534
spec 3501 1 3532
mp 624 3536 809
mp 3411 3535 3537
intro 3538
intro 3539
gen 3540
gen 3541
gen 3542
gen 3543
gen 3544
mp 631 3403 3545
intro 3546
mp 307 809 809
intro 3548
intro 3549
mp 324 809 3550
intro 3551
dne 3552
mp 307 809 3553
mp 322 809 809
intro 3555
intro 3556
mp 324 809 3557
intro 3558
dne 3559
spec 3414 1 809
* 428 5
+ 3562 17
= 3563 1
= 1 364
refl 127
law 3566
subst 3565 127 318 809 3567
= 3563 42
= 470 461
spec 66 303 809
spec 3570 1 3571
refl 309
law 3573
subst 3569 308 317 3572 3574
subst 3564 318 127 3568 3575
mp 310 3561 3576
intro 3577
mp 3416 809 3578
intro 3579
gen 3580
mp 321 3560 3581
intro 3582
dne 3583
mp 313 3554 3584
intro 3585
intro 3586
gen 3587
gen 3588
gen 3589
gen 3590
mp 612 3547 3591
intro 3592
imp 573 89
all 3594
= 112 17
+ 568 17
= 569 3597
+ 1 127
= 3599 2485
= 127 112
imp 3600 3601
+ 1 364
= 3603 13
= 364 5
imp 3604 3605
all 3606
spec 46 112 809
spec 3607 17 3608
spec 3602 568 3609
* 563 17
+ 3611 127
= 3612 1
= 512 1
* 563 1
+ 3615 112
+ 3611 112
= 3616 3617
= 1 5
imp 264 1534
imp 121 3620
spec 214 5 809
spec 3621 1 3622
= 665 563
imp 3624 89
all 3625
imp 3626 89
= 562 892
imp 3628 89
all 3629
imp 3630 89
+ 2155 112
= 3632 512
+ 3615 127
= 3634 512
imp 3635 204
imp 3633 3636
imp 3631 3637
= 2296 810
imp 3639 89
all 3640
imp 3641 89
+ 2297 127
= 3643 519
* 892 1
+ 3645 364
= 3646 519
imp 3647 204
imp 3644 3648
imp 3642 3649
all 3650
= 2494 865
imp 3652 89
all 3653
imp 3654 89
+ 2495 364
= 3656 690
* 810 1
+ 3658 17
= 3659 690
imp 3660 204
imp 3657 3661
imp 3655 3662
all 3663
all 3664
= 562 962
imp 3666 89
all 3667
imp 3668 89
* 865 5
+ 3670 112
= 3671 723
* 865 1
+ 3673 17
= 3674 723
imp 3675 204
imp 3672 3676
imp 3669 3677
all 3678
all 3679
all 3680
= 569 1007
= 572 1007
imp 3683 204
imp 3682 3684
imp 567 3685
all 3686
all 3687
all 3688
all 3689
spec 581 364 809
spec 3690 127 3691
spec 3681 17 3692
spec 3665 112 3693
spec 3651 1 3694
spec 3638 5 3695
mp 3627 3696 809
mp 573 3697 809
mp 570 3698 809
mp 108 3623 3699
= 2296 892
imp 3701 89
all 3702
imp 3703 89
= 3612 512
= 3616 512
imp 3706 264
imp 3705 3707
imp 3704 3708
= 2494 810
imp 3710 89
all 3711
imp 3712 89
+ 2297 364
= 3714 519
+ 3645 127
= 3716 519
imp 3717 204
imp 3715 3718
imp 3713 3719
all 3720
= 1607 865
imp 3722 89
all 3723
imp 3724 89
+ 2495 512
= 3726 690
imp 3727 3661
imp 3725 3728
all 3729
all 3730
spec 3681 112 3692
spec 3731 17 3732
spec 3721 5 3733
spec 3709 1 3734
mp 567 3735 809
mp 570 3736 809
mp 573 3737 809
mp 204 3700 3738
subst 1572 5 1 3739 1574
refl 1
law 3741
subst 3619 1 5 3740 3742
refl 3597
law 3744
subst 3618 5 1 3743 3745
= 1 3632
refl 572
law 3748
subst 3747 572 364 809 3749
subst 3614 572 3597 3746 3750
subst 3613 364 3597 3751 809
mp 3598 3610 3752
mp 3596 809 3753
intro 3754
gen 3755
mp 3595 809 3756
intro 3757
dne 3758
mp 37 809 3759
intro 3760
gen 3761
mp 590 809 3762
intro 3763
dne 3764
intro 3765
mp 598 809 809
intro 3767
intro 3768
mp 600 809 3769
intro 3770
dne 3771
mp 598 3766 3772
intro 3773
mp 287 809 809
intro 3775
intro 3776
mp 600 809 3777
intro 3778
dne 3779
mp 287 3774 3780
intro 3781
mp 601 3782 809
intro 3783
mp 591 809 809
intro 3785
intro 3786
mp 593 809 3787
intro 3788
dne 3789
mp 591 3784 3790
intro 3791
mp 586 809 809
intro 3793
intro 3794
mp 593 809 3795
intro 3796
dne 3797
mp 586 3792 3798
intro 3799
mp 594 3800 809
intro 3801
intro 3802
gen 3803
gen 3804
gen 3805
gen 3806
mp 607 3593 3807
intro 3808
s 3612
+ 3810 1
= 3811 3612
imp 3812 89
all 3813
imp 3814 89
spec 181 569 809
+ 3632 1
= 3817 3612
imp 3818 89
all 3819
imp 3820 89
= 3811 3632
imp 3822 89
all 3823
imp 3824 89
* 892 112
+ 3826 364
s 3827
+ 3828 1
* 892 17
+ 3830 127
= 3829 3831
imp 3832 89
all 3833
imp 3834 89
+ 3831 1
= 3836 5
imp 3837 89
all 3838
imp 3839 89
= 3829 5
imp 3841 89
all 3842
imp 3843 89
imp 3840 3844
imp 3835 3845
* 810 127
+ 3847 512
s 3848
+ 3849 1
= 3850 17
imp 3851 89
all 3852
imp 3853 89
= 3850 5
imp 3855 89
all 3856
imp 3857 89
imp 108 3858
imp 3854 3859
all 3860
s 569
spec 125 3862 809
spec 3861 572 3863
spec 3846 569 3864
+ 3611 563
+ 3866 1
= 3867 3632
imp 3868 89
all 3869
imp 3870 89
= 3811 3866
imp 3872 89
all 3873
imp 3874 89
+ 3826 892
= 3829 3876
imp 3877 89
all 3878
imp 3879 89
+ 3876 1
= 3881 5
imp 3882 89
all 3883
imp 3884 89
imp 3885 3844
imp 3880 3886
+ 568 561
spec 3861 3888 3863
spec 3887 572 3889
+ 3611 561
+ 3891 1
= 3892 3866
imp 3893 89
all 3894
imp 3895 89
= 3811 3891
imp 3897 89
all 3898
imp 3899 89
+ 3826 563
= 3829 3901
imp 3902 89
all 3903
imp 3904 89
+ 3901 1
= 3906 5
imp 3907 89
all 3908
imp 3909 89
imp 3910 3844
imp 3905 3911
+ 568 283
spec 3861 3913 3863
spec 3912 3888 3914
= 3862 3913
= 3810 1
imp 3917 3844
spec 110 3862 809
spec 3918 3913 3919
= 1 3891
addS 568 112
law 3922
refl 3913
law 3924
subst 3921 3913 3862 3923 3925
mp 3916 3920 3926
mp 3900 3915 3927
+ 3611 1
= 3929 3611
imp 3930 89
all 3931
imp 3932 89
+ 3826 1
= 3934 3826
imp 3935 89
all 3936
imp 3937 89
= 2296 5
imp 3939 89
all 3940
imp 3941 89
+ 3826 5
= 3906 3943
imp 3944 89
all 3945
imp 3946 89
imp 3942 3947
imp 3938 3948
+ 3847 1
= 3950 3847
imp 3951 89
all 3952
imp 3953 89
+ 3847 17
+ 3955 1
+ 3847 5
= 3956 3957
imp 3958 89
all 3959
imp 3960 89
imp 108 3961
imp 3954 3962
all 3963
+ 1721 1
= 3965 112
imp 3966 89
all 3967
imp 3968 89
+ 1721 17
+ 3970 1
= 3971 135
imp 3972 89
all 3973
imp 3974 89
imp 108 3975
imp 3969 3976
all 3977
all 3978
spec 144 568 809
spec 3979 568 3980
spec 3964 283 3981
spec 3949 561 3982
spec 92 568 809
mp 3933 3983 3984
mp 567 3985 809
mp 3896 3928 3986
mp 3875 3890 3987
+ 2155 1
= 3989 3632
imp 3990 89
all 3991
imp 3992 89
= 3867 2155
imp 3994 89
all 3995
imp 3996 89
= 3881 3830
imp 3998 89
all 3999
imp 4000 89
+ 3830 1
= 4002 5
imp 4003 89
all 4004
imp 4005 89
imp 4006 3885
imp 4001 4007
+ 3847 810
+ 4009 1
= 4010 17
imp 4011 89
all 4012
imp 4013 89
= 4010 5
imp 4015 89
all 4016
imp 4017 89
imp 108 4018
imp 4014 4019
all 4020
spec 125 3888 809
spec 4021 571 4022
spec 4008 572 4023
* 563 168
+ 4025 1
= 4026 2155
imp 4027 89
all 4028
imp 4029 89
= 3867 4025
imp 4031 89
all 4032
imp 4033 89
* 892 283
= 3881 4035
imp 4036 89
all 4037
imp 4038 89
+ 4035 1
= 4040 5
imp 4041 89
all 4042
imp 4043 89
imp 4044 3885
imp 4039 4045
* 561 6
spec 4021 4047 4022
spec 4046 571 4048
= 3888 4047
= 3866 1
imp 4051 3885
spec 110 3888 809
spec 4052 4047 4053
= 1 4025
mulS 561 5
law 4056
refl 4047
law 4058
subst 4055 4047 3888 4057 4059
mp 4050 4054 4060
mp 4034 4049 4061
= 2296 563
imp 4063 89
all 4064
imp 4065 89
= 2494 892
imp 4067 89
all 4068
imp 4069 89
= 4040 2297
imp 4071 89
all 4072
imp 4073 89
imp 1287 4074
imp 4070 4075
= 1607 810
imp 4077 89
all 4078
imp 4079 89
* 810 17
+ 4081 1
= 4082 2495
imp 4083 89
all 4084
imp 4085 89
imp 108 4086
imp 4080 4087
all 4088
= 1620 112
imp 4090 89
all 4091
imp 4092 89
* 865 17
+ 4094 1
= 4095 148
imp 4096 89
all 4097
imp 4098 89
imp 108 4099
imp 4093 4100
all 4101
all 4102
spec 157 561 809
spec 4103 561 4104
spec 4089 6 4105
spec 4076 1 4106
spec 92 561 809
mp 4066 4107 4108
mp 186 4109 809
mp 4030 4062 4110
mp 3997 4024 4111
= 572 572
spec 3991 17 809
mp 4113 4114 3749
intro 4115
mp 3993 4112 4116
mp 3871 3988 4117
mp 3825 3865 4118
= 572 569
= 3632 1
imp 4121 3840
spec 110 572 809
spec 4122 569 4123
= 1 3612
refl 569
law 4126
subst 4125 569 364 809 4127
subst 4121 364 569 4128 809
mp 4120 4124 4129
mp 3821 4119 4130
mp 3815 3816 4131
intro 4132
imp 204 89
spec 559 1 809
spec 558 5 4135
mp 4134 4136 809
mp 186 4133 4137
intro 4138
dne 4139
intro 4140
intro 4141
intro 4142
gen 4143
gen 4144
gen 4145
gen 4146
gen 4147
gen 4148
mp 582 3809 4149
intro 4150
imp 3619 89
spec 210 1 809
spec 209 5 4153
imp 272 264
spec 206 5 809
spec 4155 1 4156
mp 200 4157 809
mp 204 4154 4158
imp 1534 121
spec 110 5 809
spec 4160 1 4161
subst 3619 1 5 809 3742
mp 104 4162 4163
mp 108 809 4164
intro 4165
mp 4152 4159 4166
intro 4167
gen 4168
gen 4169
mp 560 4151 4170
intro 4171
+ 5 317
= 4173 127
spec 2986 317 809
* 5 428
+ 17 4176
= 4177 1
= 25 42
spec 15 5 809
spec 4179 317 4180
subst 4178 318 127 3568 4181
mp 4174 4175 4182
intro 4183
mp 2988 809 4184
intro 4185
gen 4186
mp 321 3560 4187
intro 4188
dne 4189
intro 4190
gen 4191
gen 4192
gen 4193
gen 4194
mp 557 4172 4195
intro 4196
= 7 127
imp 4198 89
all 4199
imp 4200 89
* 6 364
s 4202
* 4203 1
* 2824 17
s 4205
= 4204 4206
imp 4207 89
all 4208
imp 4209 89
imp 4201 4210
all 4211
imp 4212 89
all 4213
imp 204 368
imp 229 4215
all 4216
* 6 512
s 4218
* 4219 1
* 1302 17
s 4221
= 4220 4222
imp 4223 89
all 4224
imp 4225 89
imp 423 4226
all 4227
imp 4228 89
all 4229
imp 4230 89
imp 4217 4231
imp 359 4232
spec 442 17 809
spec 4233 5 4234
mp 493 4235 809
mp 500 4236 809
+ 2829 112
= 5 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 3423 4243
imp 4244 89
imp 699 2431
imp 683 4246
all 4247
all 4248
imp 4249 89
imp 4245 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
s 3562
* 427 364
+ 4257 17
* 4256 4258
+ 364 4259
= 4260 462
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 460 4265
imp 4266 89
* 2859 112
s 4268
* 2858 519
+ 4270 127
* 4269 4271
+ 519 4272
= 4273 521
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 518 4278
imp 4279 89
imp 528 4280
imp 511 4281
all 4282
all 4283
imp 4284 89
imp 4267 4285
imp 4286 89
s 308
* 302 127
+ 4289 5
* 4288 4290
+ 127 4291
spec 4253 4292 809
= 25 427
imp 4294 89
all 4295
imp 4296 89
imp 121 1543
spec 175 5 809
spec 4298 302 4299
= 128 427
imp 4301 89
all 4302
imp 4303 89
= 25 127
imp 4305 89
all 4306
imp 4307 89
= 113 364
imp 4309 89
all 4310
imp 4311 89
imp 2197 121
imp 4312 4313
= 128 17
imp 4315 89
all 4316
imp 4317 89
imp 108 635
imp 4318 4319
all 4320
spec 125 5 809
spec 4321 112 4322
spec 4314 302 4323
mp 4308 4324 809
+ 1176 1
= 4326 427
imp 4327 89
all 4328
imp 4329 89
= 128 1176
imp 4331 89
all 4332
imp 4333 89
* 51 364
= 2193 4335
imp 4336 89
all 4337
imp 4338 89
+ 4335 1
= 4340 5
imp 4341 89
all 4342
imp 4343 89
imp 4344 2197
imp 4339 4345
= 2205 17
imp 4347 89
all 4348
imp 4349 89
imp 108 2209
imp 4350 4351
all 4352
spec 125 112 809
spec 4353 1153 4354
spec 4346 302 4355
= 112 1153
imp 3216 2197
spec 110 112 809
spec 4358 1153 4359
= 1 1176
spec 56 112 809
refl 1153
law 4363
subst 4361 1153 112 4362 4364
mp 4357 4360 4365
mp 4334 4356 4366
= 128 127
imp 4368 89
all 4369
imp 4370 89
= 216 283
imp 4372 89
all 4373
imp 4374 89
= 216 561
imp 4376 89
all 4377
imp 4378 89
= 4340 568
imp 4380 89
all 4381
imp 4382 89
imp 2197 4383
imp 4379 4384
= 216 563
imp 4386 89
all 4387
imp 4388 89
+ 1191 1
= 4390 2155
imp 4391 89
all 4392
imp 4393 89
imp 108 4394
imp 4389 4395
all 4396
= 4390 148
imp 4398 89
all 4399
imp 4400 89
imp 108 4401
imp 493 4402
all 4403
all 4404
spec 157 51 809
spec 4405 168 4406
spec 4397 112 4407
spec 4385 112 4408
spec 220 17 809
mp 4375 4409 4410
spec 92 112 809
mp 4371 4411 4412
mp 4330 4367 4413
mp 4304 4325 4414
mp 4297 4300 4415
mp 460 809 4416
* 1 4290
+ 4418 127
* 4419 303
+ 4420 5
= 4292 4421
spec 4262 4419 809
s 470
* 4424 4258
+ 364 4425
* 1 4258
+ 4427 364
* 4428 428
+ 4429 17
= 4426 4430
s 3424
* 2823 512
+ 4433 5
* 4432 4434
+ 512 4435
* 1 4434
+ 4437 512
* 4438 2824
+ 4439 5
= 4436 4440
all 4441
s 3447
* 2858 17
+ 4444 5
* 4443 4445
+ 17 4446
* 1 4445
+ 4448 17
* 4449 2859
+ 4450 5
= 4447 4451
all 4452
all 4453
spec 455 302 809
spec 4454 127 4455
spec 4442 5 4456
spec 4431 1 4457
mp 4422 4423 4458
intro 4459
mp 4264 4417 4460
intro 4461
mp 4267 809 4462
= 3502 4272
imp 4464 89
all 4465
imp 4466 89
* 1885 1
= 4468 5
imp 4469 89
all 4470
imp 4471 89
+ 690 5
= 4473 1922
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 1921 4478
imp 4479 89
imp 4472 4480
imp 1929 4481
+ 4433 112
* 4206 4483
= 169 1931
imp 4485 89
all 4486
imp 4487 89
+ 1936 17
= 723 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
* 1931 1
= 4497 5
imp 4498 89
all 4499
imp 4500 89
+ 723 5
= 4502 4489
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4488 4507
imp 4508 89
imp 4501 4509
imp 4496 4510
all 4511
= 169 2571
imp 4513 89
all 4514
imp 4515 89
+ 2576 17
= 1007 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
* 2571 1
= 4525 5
imp 4526 89
all 4527
imp 4528 89
+ 1007 5
= 4530 4517
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4516 4535
imp 4536 89
imp 4529 4537
imp 4524 4538
all 4539
all 4540
= 1059 462
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 460 4546
imp 4547 89
+ 1059 5
= 4549 462
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 460 4554
imp 4555 89
imp 474 4556
imp 4548 4557
all 4558
all 4559
all 4560
spec 488 512 809
spec 4561 364 4562
spec 4541 5 4563
spec 4512 1 4564
spec 4482 4484 4565
mp 528 4566 809
= 3502 4269
imp 4568 89
all 4569
imp 4570 89
* 892 519
s 4572
* 4573 127
s 4574
= 4468 4575
imp 4576 89
all 4577
imp 4578 89
* 4575 5
= 4468 4580
imp 4581 89
all 4582
imp 4583 89
imp 4579 4584
= 4497 17
imp 4586 89
all 4587
imp 4588 89
= 4497 69
imp 4590 89
all 4591
imp 4592 89
imp 4589 4593
all 4594
spec 249 4203 809
spec 4595 4206 4596
spec 4585 4483 4597
= 7 512
imp 4599 89
all 4600
imp 4601 89
* 6 519
s 4603
* 4604 1
= 4605 4575
imp 4606 89
all 4607
imp 4608 89
imp 4602 4609
spec 4610 5 809
mp 511 4611 809
mp 4571 4598 4612
mp 4467 4567 4613
intro 4614
intro 4615
gen 4616
gen 4617
mp 4284 4463 4618
intro 4619
mp 4287 4293 4620
intro 4621
mp 4255 809 4622
intro 4623
gen 4624
mp 4214 4237 4625
intro 4626
dne 4627
intro 4628
intro 4629
intro 4630
gen 4631
gen 4632
gen 4633
gen 4634
mp 552 4197 4635
intro 4636
mp 460 809 809
intro 4638
intro 4639
mp 468 809 4640
intro 4641
dne 4642
mp 460 809 4643
mp 466 809 809
intro 4645
intro 4646
mp 468 809 4647
intro 4648
dne 4649
+ 512 17
= 4651 4238
imp 4652 89
all 4653
imp 4654 89
= 3424 17
imp 4656 89
all 4657
+ 519 112
+ 2864 127
= 4659 4660
imp 4661 89
all 4662
imp 4663 89
* 8 2824
+ 4665 112
= 4651 4666
spec 4662 8 809
* 18 2859
+ 4669 127
= 2485 4670
* 5 2824
+ 4672 112
= 1 519
refl 512
law 4675
subst 4674 512 4673 809 4676
* 17 2859
+ 4678 127
+ 4679 1
= 4680 4670
= 1 112
* 2859 5
= 1 4683
refl 3424
law 4685
subst 4684 3424 17 809 4686
refl 17
law 4688
subst 4682 17 3424 4687 4689
+ 4679 4683
= 4691 1
* 127 364
* 1 4693
* 1 364
* 5 4693
* 5 364
+ 4697 112
+ 4696 4698
+ 5 4699
+ 4695 4700
+ 4694 4701
+ 1 4702
= 1 4670
= 4670 1
+ 4696 4697
+ 5 4706
+ 4695 4707
+ 4694 4708
+ 1 4709
+ 4710 112
* 364 512
* 5 4712
* 5 512
* 17 4712
* 17 512
+ 4715 4716
+ 17 4717
+ 4714 4718
+ 4713 4719
+ 5 4720
+ 4721 127
= 4722 1
+ 4709 112
+ 1 4724
+ 4720 127
+ 5 4726
= 4727 8
= 4726 1
+ 4708 112
+ 4694 4730
+ 4719 127
+ 4713 4732
+ 4713 1
= 4733 4734
= 4732 1
+ 4707 112
+ 4695 4737
+ 4718 127
+ 4714 4739
+ 4714 1
= 4740 4741
= 4739 1
+ 4706 112
+ 5 4744
+ 4717 127
+ 17 4746
= 4747 25
+ 4717 1
+ 4716 1
+ 4715 4750
= 4749 4751
* 512 519
* 112 4753
+ 4754 5
+ 4755 1
+ 4754 8
= 4756 4757
all 4758
spec 23 4696 809
spec 4759 4697 4760
spec 4752 112 4761
refl 4745
law 4763
subst 4748 4744 4699 4762 4764
+ 4718 1
+ 17 4749
= 4766 4767
+ 112 8
= 159 4769
all 4770
spec 23 5 809
spec 4771 4706 4772
spec 4768 112 4773
subst 4743 4745 4700 4765 4774
refl 4738
law 4776
subst 4742 4737 4700 4775 4777
+ 4719 1
+ 4714 4766
= 4779 4780
* 17 519
+ 4782 5
+ 4783 1
+ 4782 8
= 4784 4785
all 4786
spec 23 4695 809
spec 4787 4707 4788
spec 4781 112 4789
subst 4736 4738 4701 4778 4790
refl 4731
law 4792
subst 4735 4730 4701 4791 4793
+ 4720 1
+ 4713 4779
= 4795 4796
* 17 4753
+ 4798 5
+ 4799 1
+ 4798 8
= 4800 4801
all 4802
spec 23 4694 809
spec 4803 4708 4804
spec 4797 112 4805
subst 4729 4731 4702 4794 4806
refl 4725
law 4808
subst 4728 4724 4702 4807 4809
+ 4721 1
+ 5 4795
= 4811 4812
spec 23 1 809
spec 22 4709 4814
spec 4813 112 4815
subst 4723 4725 4703 4810 4816
= 4670 3599
= 4669 1
+ 4693 364
+ 51 4820
* 13 4821
+ 5 17
+ 4712 512
+ 51 4824
* 4823 4825
= 4826 1
+ 4694 4695
+ 1 4828
+ 4829 4707
+ 4713 4714
+ 5 4831
+ 4832 4718
= 4833 1
+ 4828 4707
+ 1 4835
+ 4831 4718
+ 5 4837
= 4838 8
+ 4831 1
+ 4713 4741
= 4840 4841
spec 4803 4695 4804
spec 4842 4707 4843
refl 4836
law 4845
subst 4839 4835 4709 4844 4846
+ 4832 1
+ 5 4840
= 4848 4849
spec 22 4828 4814
spec 4850 4707 4851
subst 4834 4836 4710 4847 4852
* 1 4821
* 5 4821
+ 4854 4855
* 5 4825
* 17 4825
+ 4857 4858
= 4859 1
+ 4829 4855
+ 4832 4858
= 4862 4848
= 4858 1
* 5 51
* 5 4820
+ 4865 4866
* 17 51
* 17 4824
+ 4868 4869
= 4870 1
+ 5 4866
+ 17 4869
= 4873 25
+ 4712 1
* 17 4875
+ 4715 70
= 4876 4877
* 112 8
+ 148 238
= 4879 4880
all 4881
spec 74 5 809
spec 4882 4693 4883
spec 4878 364 4884
refl 4872
law 4886
subst 4874 4866 4706 4885 4887
+ 1 4869
= 4870 4889
spec 53 5 809
refl 4867
law 4892
subst 4890 4865 5 4891 4893
subst 4871 4872 4707 4888 4894
* 17 216
+ 4868 70
= 4896 4897
spec 4882 51 4883
spec 4898 4820 4899
subst 4864 4867 4707 4895 4900
refl 4861
law 4902
subst 4863 4855 4707 4901 4903
+ 1 4858
= 4859 4905
= 4857 1
* 1 4820
+ 52 4908
* 5 4824
+ 4865 4910
= 4911 1
+ 1 4908
+ 5 4910
= 4914 8
* 5 4875
+ 4713 59
= 4916 4917
spec 74 1 809
spec 73 4693 4919
spec 4918 364 4920
refl 4913
law 4922
subst 4915 4908 4828 4921 4923
+ 1 4910
= 4911 4925
spec 53 1 809
refl 4909
law 4928
subst 4926 52 1 4927 4929
subst 4912 4913 4829 4924 4930
* 5 216
+ 4865 59
= 4932 4933
spec 73 51 4919
spec 4934 4820 4935
subst 4907 4909 4829 4931 4936
refl 4856
law 4938
subst 4906 4854 4829 4937 4939
subst 4860 4861 4830 4904 4940
* 4823 1
+ 59 70
= 4942 4943
spec 80 1 809
spec 79 5 4945
spec 4944 4821 4946
subst 4827 4856 4830 4941 4947
subst 4827 4830 4710 4853 4948
* 13 2824
* 4823 2859
= 4951 4942
= 2859 1
+ 4820 51
+ 4824 51
= 4955 1
+ 51 364
+ 4693 4957
+ 4712 216
+ 51 4875
= 4959 4960
+ 4753 8
+ 4753 1
+ 5 4963
= 4962 4964
all 4965
spec 34 4693 809
spec 4966 51 4967
spec 4961 364 4968
+ 364 51
+ 4693 4970
+ 512 51
+ 4712 4972
= 4973 4875
+ 1 512
= 2205 4975
spec 15 364 809
spec 4976 51 4977
refl 4971
law 4979
subst 4974 4970 4957 4978 4980
+ 4824 1
+ 4712 2205
= 4982 4983
+ 4753 5
+ 4985 1
= 4986 4962
all 4987
spec 23 4693 809
spec 4988 364 4989
spec 4984 51 4990
subst 4956 4971 4958 4981 4991
subst 4956 4958 4821 4969 4992
s 4820
= 1 4955
+ 4820 0
s 4996
+ 4824 0
s 4998
= 4999 193
add0 4820
law 5001
refl 4997
law 5003
subst 5000 4996 4820 5002 5004
addS 4820 0
law 5006
subst 4956 4997 4994 5005 5007
refl 4954
law 5009
subst 4995 4954 4994 5008 5010
= 2859 193
= 2858 1
+ 51 127
* 5014 364
* 4957 512
= 5016 1
+ 364 4693
spec 4976 4693 4977
+ 4335 4693
* 51 512
+ 5021 4712
+ 1 4712
= 5022 5023
spec 56 364 809
refl 5020
law 5026
subst 5024 4335 364 5025 5027
* 4957 1
* 364 1
+ 55 5030
= 5029 5031
+ 51 5
* 5033 1
+ 55 59
= 5034 5035
all 5036
spec 80 51 809
spec 5037 127 5038
spec 5032 364 5039
subst 5017 5020 5018 5028 5040
subst 5017 5018 4820 5019 5041
* 1 512
= 2858 5043
= 563 1
+ 127 51
= 2193 3603
spec 15 127 809
spec 5047 51 5048
= 1 4970
= 4970 1
+ 127 0
s 5052
+ 364 0
s 5054
= 5055 193
add0 127
law 5057
refl 5053
law 5059
subst 5056 5052 127 5058 5060
addS 127 0
law 5062
subst 5051 5053 561 5061 5063
refl 5046
law 5065
subst 5050 5046 561 5064 5066
subst 5045 5046 5014 5049 5067
refl 2823
law 5069
subst 5044 561 5014 5068 5070
subst 5013 5015 4820 5042 5071
refl 2824
law 5073
subst 5012 2823 4820 5072 5074
subst 4953 4994 4954 5011 5075
subst 4953 4954 4821 4993 5076
refl 4950
law 5078
subst 4952 2824 4821 5077 5079
= 4669 2864
spec 4179 1 4180
refl 4665
law 5083
subst 5081 8 13 5082 5084
subst 4819 4950 4822 5080 5085
subst 4819 4822 4710 4949 5086
refl 4666
law 5088
subst 4818 4665 4710 5087 5089
subst 4705 4711 4703 4817 5090
subst 4704 4666 4703 5091 5089
+ 4700 4829
+ 4716 127
+ 4715 5094
+ 17 5095
+ 5096 4832
= 5097 1
+ 4695 4699
+ 4694 5099
+ 1 5100
+ 5 5101
+ 4714 5095
+ 4713 5103
+ 5 5104
+ 17 5105
= 5106 1
+ 5 5100
+ 1 5108
+ 17 5104
+ 5 5110
= 5111 8
= 5110 1
+ 5 5099
+ 4694 5114
+ 17 5103
+ 4713 5116
= 5117 4734
+ 17 4741
+ 4714 25
= 5119 5120
+ 5 113
= 4769 5122
all 5123
spec 34 5 809
spec 5124 4695 5125
spec 5121 4699 5126
refl 5115
law 5128
subst 5118 5114 4701 5127 5129
+ 17 4734
+ 4713 25
= 5131 5132
spec 5124 4694 5125
spec 5133 5099 5134
subst 5113 5115 4702 5130 5135
refl 5109
law 5137
subst 5112 5108 4702 5136 5138
spec 5124 1 5125
spec 32 5100 5140
subst 5107 5109 4703 5139 5141
+ 4699 4829
+ 5 5143
+ 5095 4832
+ 17 5145
= 5146 25
= 5145 1
+ 4695 4698
+ 4694 5149
+ 1 5150
+ 4696 5151
+ 4714 5094
+ 4713 5153
+ 5 5154
+ 4715 5155
= 5156 1
+ 4696 5150
+ 1 5158
+ 4715 5154
+ 5 5160
= 5161 8
= 5160 1
+ 4696 5149
+ 4694 5164
+ 4715 5153
+ 4713 5166
= 5167 4734
+ 4715 4741
+ 4715 1
+ 4714 5170
= 5169 5171
+ 4754 1
+ 5 5173
= 4757 5174
all 5175
spec 34 4696 809
spec 5176 4695 5177
spec 5172 4698 5178
refl 5165
law 5180
subst 5168 5164 5099 5179 5181
+ 4715 4734
+ 4713 5170
= 5183 5184
spec 5176 4694 5177
spec 5185 5149 5186
subst 5163 5165 5100 5182 5187
refl 5159
law 5189
subst 5162 5158 5100 5188 5190
+ 4715 8
+ 5 5170
= 5192 5193
spec 5176 1 5177
spec 5194 5150 5195
subst 5157 5159 5101 5191 5196
+ 4698 4829
+ 4696 5198
+ 5094 4832
+ 4715 5200
= 5201 5170
= 5200 1
+ 4695 112
+ 4694 5204
+ 1 5205
+ 4697 5206
+ 4714 127
+ 4713 5208
+ 5 5209
+ 4716 5210
= 5211 1
+ 4697 5205
+ 1 5213
+ 4716 5209
+ 5 5215
= 5216 8
= 5215 1
+ 4697 5204
+ 4694 5219
+ 4716 5208
+ 4713 5221
= 5222 4734
+ 4716 4741
+ 4714 4750
= 5224 5225
* 112 519
+ 5227 8
+ 5227 1
+ 5 5229
= 5228 5230
all 5231
spec 34 4697 809
spec 5232 4695 5233
spec 5226 112 5234
refl 5220
law 5236
subst 5223 5219 5149 5235 5237
+ 4716 4734
+ 4713 4750
= 5239 5240
spec 5232 4694 5233
spec 5241 5204 5242
subst 5218 5220 5150 5238 5243
refl 5214
law 5245
subst 5217 5213 5150 5244 5246
+ 4716 8
+ 5 4750
= 5248 5249
spec 5232 1 5233
spec 5250 5205 5251
subst 5212 5214 5151 5247 5252
+ 112 4829
+ 4697 5254
+ 127 4832
+ 4716 5256
= 5257 4750
= 5256 1
+ 112 4828
+ 1 5260
+ 127 4831
+ 5 5262
= 5263 8
= 5262 1
+ 112 4695
+ 4694 5266
+ 127 4714
+ 4713 5268
= 5269 4734
= 128 3599
spec 15 112 809
spec 5271 4695 5272
refl 5267
law 5274
subst 5270 5266 5204 5273 5275
+ 127 4734
+ 4713 128
= 5277 5278
+ 364 8
+ 5 2193
= 5280 5281
all 5282
spec 34 112 809
spec 5283 4694 5284
spec 5279 4695 5285
subst 5265 5267 5205 5276 5286
refl 5261
law 5288
subst 5264 5260 5205 5287 5289
+ 127 8
+ 5 128
= 5291 5292
spec 5283 1 5284
spec 5293 4828 5294
subst 5259 5261 5206 5290 5295
refl 5255
law 5297
subst 5258 5254 5206 5296 5298
+ 5094 1
+ 4716 128
= 5300 5301
+ 5227 5
+ 5303 1
= 5304 5228
all 5305
spec 23 4697 809
spec 5306 112 5307
spec 5302 4829 5308
subst 5203 5255 5207 5299 5309
subst 5203 5207 5151 5253 5310
refl 5199
law 5312
subst 5202 5198 5151 5311 5313
+ 5095 1
+ 4715 5300
= 5315 5316
spec 4759 4698 4760
spec 5317 4829 5318
subst 5148 5199 5152 5314 5319
subst 5148 5152 5101 5197 5320
refl 5144
law 5322
subst 5147 5143 5101 5321 5323
+ 5096 1
+ 17 5315
= 5325 5326
spec 4771 4699 4772
spec 5327 4829 5328
subst 5098 5144 5102 5324 5329
subst 5098 5102 4703 5142 5330
+ 4700 3424
+ 5096 4683
= 5333 5325
= 4683 1
* 4821 1
* 4825 5
= 5337 1
* 4820 1
+ 55 5339
* 4824 5
+ 760 5341
= 5342 1
+ 1 5339
+ 5 5341
= 5345 8
= 5341 1
* 4693 1
+ 5348 5030
* 4712 5
* 512 5
+ 5350 5351
= 5352 1
+ 4694 5030
+ 4713 5351
= 5355 4734
* 512 1
= 5357 5043
spec 66 364 809
spec 5358 1 5359
refl 5354
law 5361
subst 5356 5030 4695 5360 5362
+ 1 5351
= 5352 5364
= 5350 1
* 127 4695
* 364 4714
= 5368 1
* 1 127
* 5370 364
* 4697 1
* 5 5030
= 5372 5373
spec 86 1 809
spec 85 127 5375
spec 5374 364 5376
* 127 1
* 5378 364
* 364 5
* 5380 512
= 5381 5043
= 5030 4695
spec 66 127 809
spec 5383 1 5384
refl 5379
law 5386
subst 5382 5378 5370 5385 5387
= 1 5381
* 5380 1
* 364 59
= 5390 5391
* 5351 1
* 512 59
= 5393 5394
all 5395
spec 86 127 809
spec 5396 1 5397
spec 5392 364 5398
subst 5389 5379 5367 5399 5387
subst 5369 5379 5371 5388 5400
subst 5369 5371 4694 5377 5401
* 127 5030
* 364 5351
= 5404 5030
refl 5403
law 5406
subst 5405 5030 4695 5360 5407
* 4712 1
* 364 5357
= 5409 5410
spec 5396 364 5397
spec 5411 1 5412
subst 5366 5403 5367 5408 5413
subst 5366 5367 4694 5402 5414
refl 5349
law 5416
subst 5365 5348 4694 5415 5417
subst 5353 5354 4828 5363 5418
* 4824 1
+ 5409 5357
= 5420 5421
* 4985 1
* 4753 1
+ 5424 59
= 5423 5425
all 5426
spec 80 4693 809
spec 5427 364 5428
spec 5422 1 5429
subst 5347 5349 4828 5419 5430
refl 5344
law 5432
subst 5346 5339 4828 5431 5433
+ 1 5341
= 5342 5435
spec 56 1 809
refl 5340
law 5438
subst 5436 55 1 5437 5439
subst 5343 5344 4829 5434 5440
* 4825 1
+ 55 5420
= 5442 5443
spec 5037 4820 5038
spec 5444 1 5445
subst 5338 5340 4829 5441 5446
= 4683 64
subst 5448 2824 4821 5077 4686
subst 5335 5336 4829 5447 5449
refl 5332
law 5451
subst 5334 3424 4829 5450 5452
+ 1 4683
= 4691 5454
= 4679 1
= 4679 3599
= 4678 1
= 4678 70
refl 4672
law 5460
subst 5459 2824 4821 5077 5461
subst 5458 4855 4707 4901 5462
refl 4673
law 5464
subst 5457 4672 4707 5463 5465
subst 5456 4737 4700 4775 5466
+ 4673 3424
refl 5468
law 5469
subst 5455 4673 4700 5467 5470
subst 4692 5332 5093 5453 5471
subst 4692 5093 4703 5331 5472
subst 4692 4703 4666 5092 5473
subst 4681 3424 17 4690 5474
subst 4671 4673 512 4677 5475
mp 4667 4668 5476
intro 5477
mp 4664 809 5478
intro 5479
gen 5480
mp 4658 809 5481
intro 5482
dne 5483
mp 4655 809 5484
intro 5485
gen 5486
mp 465 4650 5487
intro 5488
dne 5489
mp 479 4644 5490
intro 5491
intro 5492
intro 5493
gen 5494
gen 5495
gen 5496
gen 5497
gen 5498
mp 489 4637 5499
intro 5500
* 127 112
+ 5502 17
* 666 5503
+ 112 5504
= 5505 1
* 5 112
* 1 5507
* 17 112
* 1 5509
* 112 112
* 17 5511
* 1 5512
+ 17 5509
+ 5 5514
+ 5513 5515
+ 5510 5516
+ 5508 5517
+ 64 5518
* 5 5503
+ 5520 112
* 5521 561
+ 5522 17
= 1 5523
= 5523 1
+ 5513 5514
+ 5510 5526
+ 5508 5527
+ 64 5528
+ 5529 5
* 5 17
* 5 980
* 112 127
* 5 5533
* 127 127
* 112 5535
* 5 5536
+ 112 5533
+ 5537 5538
+ 5534 5539
+ 5532 5540
+ 5531 5541
+ 5542 17
= 5543 1
+ 5528 5
+ 64 5545
+ 5541 17
+ 5531 5547
+ 5531 1
= 5548 5549
= 5547 1
+ 5527 5
+ 5508 5552
+ 5540 17
+ 5532 5554
+ 5532 1
= 5555 5556
= 5554 1
+ 5526 5
+ 5510 5559
+ 5539 17
+ 5534 5561
+ 5534 1
= 5562 5563
= 5561 1
+ 5514 5
+ 5513 5566
+ 5538 17
+ 5537 5568
+ 5537 1
= 5569 5570
= 5568 1
+ 5 5509
+ 17 5573
+ 112 25
+ 17 113
= 5575 5576
all 5293
spec 34 17 809
spec 5578 5 5579
spec 5577 5509 5580
+ 5509 5
+ 17 5582
+ 5533 17
+ 112 5584
= 5585 113
+ 5533 1
+ 1 5533
= 5587 5588
spec 15 5509 809
spec 5589 5 5590
refl 5583
law 5592
subst 5586 5582 5573 5591 5593
+ 5538 1
+ 112 5587
= 5595 5596
+ 2283 1
= 5598 5291
all 5599
spec 23 17 809
spec 5600 5509 5601
spec 5597 5 5602
subst 5572 5583 5574 5594 5603
subst 5572 5574 5515 5581 5604
refl 5567
law 5606
subst 5571 5566 5515 5605 5607
+ 5539 1
+ 5537 5595
= 5609 5610
* 364 364
* 127 5612
* 17 5613
+ 5614 5
+ 5615 1
+ 5614 8
= 5616 5617
all 5618
spec 23 5513 809
spec 5619 5514 5620
spec 5611 5 5621
subst 5565 5567 5516 5608 5622
refl 5560
law 5624
subst 5564 5559 5516 5623 5625
+ 5540 1
+ 5534 5609
= 5627 5628
* 17 4693
+ 5630 5
+ 5631 1
+ 5630 8
= 5632 5633
all 5634
spec 23 5510 809
spec 5635 5526 5636
spec 5629 5 5637
subst 5558 5560 5517 5626 5638
refl 5553
law 5640
subst 5557 5552 5517 5639 5641
+ 5541 1
+ 5532 5627
= 5643 5644
* 112 364
* 17 5646
+ 5647 5
+ 5648 1
+ 5647 8
= 5649 5650
all 5651
spec 23 5508 809
spec 5652 5527 5653
spec 5645 5 5654
subst 5551 5553 5518 5642 5655
refl 5546
law 5657
subst 5550 5545 5518 5656 5658
+ 5542 1
+ 5531 5643
= 5660 5661
+ 5582 1
+ 5509 8
= 5663 5664
all 5665
spec 23 64 809
spec 5666 5528 5667
spec 5662 5 5668
subst 5544 5546 5519 5659 5669
= 5523 42
= 5522 1
+ 5510 17
+ 64 5673
+ 51 112
* 5674 5675
+ 5534 112
+ 5531 5677
* 5678 5014
= 5679 1
+ 64 5508
+ 5681 5527
+ 5531 5532
+ 5683 1
+ 5531 5556
= 5684 5685
spec 5666 5508 5667
spec 5686 5527 5687
* 64 5675
* 5673 5675
+ 5689 5690
* 5531 5014
* 5677 5014
+ 5692 5693
= 5694 1
+ 5681 5690
+ 5683 5693
= 5697 5684
= 5693 1
+ 5510 5513
+ 5700 5514
+ 5534 5537
+ 5702 1
+ 5534 5570
= 5703 5704
spec 5635 5513 5636
spec 5705 5514 5706
* 5510 5675
* 17 5675
+ 5708 5709
* 5534 5014
* 112 5014
+ 5711 5712
= 5713 1
+ 5700 5709
+ 5702 5712
= 5716 5703
= 5712 1
+ 4868 5509
* 112 51
+ 5720 5533
= 5721 5588
spec 53 17 809
refl 5719
law 5724
subst 5722 4868 17 5723 5725
* 112 216
+ 5720 238
= 5727 5728
* 127 8
* 127 5
+ 5731 5378
= 5730 5732
all 5733
spec 74 17 809
spec 5734 51 5735
spec 5729 112 5736
subst 5718 5719 5514 5726 5737
refl 5715
law 5739
subst 5717 5709 5514 5738 5740
+ 1 5712
= 5713 5742
= 5711 1
* 5510 51
* 5510 112
+ 5745 5746
* 5534 51
* 5534 127
+ 5748 5749
= 5750 1
+ 5510 5746
+ 5534 5749
= 5753 5563
= 5749 1
* 5509 112
* 1 5756
* 5533 127
* 5 5758
= 5759 59
* 5533 1
* 112 5378
= 5761 5762
* 5731 1
* 127 59
= 5764 5765
all 5766
spec 86 17 809
spec 5767 112 5768
spec 5763 112 5769
refl 5757
law 5771
subst 5760 5756 5512 5770 5772
* 5534 1
* 5 5761
= 5774 5775
spec 85 5509 5375
spec 5776 112 5777
subst 5755 5757 5513 5773 5778
refl 5752
law 5780
subst 5754 5746 5513 5779 5781
+ 1 5749
= 5750 5783
spec 53 5510 809
refl 5747
law 5786
subst 5784 5745 5510 5785 5787
subst 5751 5752 5700 5782 5788
* 5534 216
+ 5748 5774
= 5790 5791
* 5630 8
* 5630 5
* 5630 1
+ 5794 5795
= 5793 5796
all 5797
spec 74 5510 809
spec 5798 51 5799
spec 5792 112 5800
subst 5744 5747 5700 5789 5801
refl 5710
law 5803
subst 5743 5708 5700 5802 5804
subst 5714 5715 5701 5741 5805
* 5677 1
+ 5774 238
= 5807 5808
* 5631 1
+ 5795 59
= 5810 5811
all 5812
spec 80 5510 809
spec 5813 17 5814
spec 5809 5675 5815
subst 5699 5710 5701 5806 5816
subst 5699 5701 5527 5707 5817
refl 5696
law 5819
subst 5698 5690 5527 5818 5820
+ 1 5693
= 5694 5822
= 5692 1
* 64 51
* 64 112
+ 5825 5826
* 5531 51
* 5531 127
+ 5828 5829
= 5830 1
+ 64 5826
+ 5531 5829
= 5833 5549
* 5531 1
* 5 70
= 5835 5836
spec 85 5 5375
spec 5837 112 5838
refl 5832
law 5840
subst 5834 5826 5508 5839 5841
+ 1 5829
= 5830 5843
spec 53 64 809
refl 5827
law 5846
subst 5844 5825 64 5845 5847
subst 5831 5832 5681 5842 5848
* 5531 216
+ 5828 5835
= 5850 5851
* 5509 8
* 5509 5
* 5509 1
+ 5854 5855
= 5853 5856
all 5857
spec 74 64 809
spec 5858 51 5859
spec 5852 112 5860
subst 5824 5827 5681 5849 5861
refl 5691
law 5863
subst 5823 5689 5681 5862 5864
subst 5695 5696 5682 5821 5865
* 5678 1
+ 5835 5807
= 5867 5868
* 5582 1
+ 5855 59
= 5870 5871
all 5872
spec 80 64 809
spec 5873 5673 5874
spec 5869 5675 5875
subst 5680 5691 5682 5866 5876
subst 5680 5682 5529 5688 5877
* 5674 283
* 5678 561
= 5880 5867
= 561 1
+ 112 51
spec 5271 51 5272
= 1 5046
= 5046 1
+ 112 0
s 5887
= 5053 193
add0 112
law 5890
refl 5888
law 5892
subst 5889 5887 112 5891 5893
addS 112 0
law 5895
subst 5886 5888 283 5894 5896
refl 5883
law 5898
subst 5885 5883 283 5897 5899
subst 5882 5883 5675 5884 5900
refl 5879
law 5902
subst 5881 283 5675 5901 5903
* 1 561
= 5522 5905
= 5521 1
+ 64 5510
+ 5908 17
+ 5531 5534
+ 5910 1
+ 5531 5563
= 5911 5912
spec 5666 5510 5667
spec 5913 17 5914
= 5521 2485
= 5520 1
* 1 5573
* 5 25
+ 5531 59
= 5919 5920
spec 73 5 4919
spec 5921 5509 5922
= 5520 59
= 5503 1
= 5503 42
= 5378 5370
spec 66 112 809
spec 5927 17 5928
refl 445
law 5930
subst 5926 348 5509 5929 5931
subst 5925 5582 5573 5591 5932
refl 448
law 5934
subst 5924 445 5573 5933 5935
subst 5917 5918 5908 5923 5936
refl 449
law 5938
subst 5916 448 5908 5937 5939
subst 5907 5909 5674 5915 5940
refl 450
law 5942
subst 5906 449 5674 5941 5943
subst 5672 5879 5676 5904 5944
subst 5672 5676 5529 5878 5945
refl 451
law 5947
subst 5671 450 5529 5946 5948
subst 5525 5530 5519 5670 5949
subst 5524 451 5519 5950 5948
+ 5513 5573
+ 5510 5952
+ 5508 5953
+ 64 5954
+ 17 5955
+ 17 5533
+ 5537 5957
+ 5534 5958
+ 5532 5959
+ 5531 5960
+ 112 5961
= 5962 1
+ 17 5954
+ 64 5964
+ 112 5960
+ 5531 5966
= 5967 5549
= 5966 1
+ 17 5953
+ 5508 5970
+ 112 5959
+ 5532 5972
= 5973 5556
= 5972 1
+ 17 5952
+ 5510 5976
+ 112 5958
+ 5534 5978
= 5979 5563
= 5978 1
+ 5513 5574
+ 112 5957
+ 5537 5983
= 5984 5570
refl 5982
law 5986
subst 5985 5574 5515 5581 5987
+ 112 5570
+ 5537 113
= 5989 5990
spec 5578 5513 5579
spec 5991 5573 5992
subst 5981 5982 5516 5988 5993
refl 5977
law 5995
subst 5980 5976 5516 5994 5996
+ 112 5563
+ 5534 113
= 5998 5999
spec 5578 5510 5579
spec 6000 5952 6001
subst 5975 5977 5517 5997 6002
refl 5971
law 6004
subst 5974 5970 5517 6003 6005
+ 112 5556
+ 5532 113
= 6007 6008
spec 5578 5508 5579
spec 6009 5953 6010
subst 5969 5971 5518 6006 6011
refl 5965
law 6013
subst 5968 5964 5518 6012 6014
+ 112 5549
+ 5531 113
= 6016 6017
spec 5578 64 5579
spec 6018 5954 6019
subst 5963 5965 5519 6015 6020
= 5505 113
= 5504 1
* 1 112
+ 1 6024
+ 51 6025
* 6026 5573
* 5 127
+ 5 6028
+ 51 6029
* 6030 5957
= 6031 1
+ 5508 5700
+ 64 6033
+ 5573 6034
+ 5532 5702
+ 5531 6036
+ 5957 6037
= 6038 1
+ 5513 5509
+ 5510 6040
+ 5508 6041
+ 64 6042
+ 5 6043
+ 5537 5533
+ 5534 6045
+ 5532 6046
+ 5531 6047
+ 17 6048
= 6049 1
+ 5 6042
+ 64 6051
+ 17 6047
+ 5531 6053
= 6054 5549
= 6053 1
+ 5 6041
+ 5508 6057
+ 17 6046
+ 5532 6059
= 6060 5556
= 6059 1
+ 5 6040
+ 5510 6063
+ 17 6045
+ 5534 6065
= 6066 5563
+ 17 5570
+ 5537 25
= 6068 6069
spec 5124 5513 5125
spec 6070 5509 6071
refl 6064
law 6073
subst 6067 6063 5952 6072 6074
+ 17 5563
+ 5534 25
= 6076 6077
spec 5124 5510 5125
spec 6078 6040 6079
subst 6062 6064 5953 6075 6080
refl 6058
law 6082
subst 6061 6057 5953 6081 6083
+ 17 5556
+ 5532 25
= 6085 6086
spec 5124 5508 5125
spec 6087 6041 6088
subst 6056 6058 5954 6084 6089
refl 6052
law 6091
subst 6055 6051 5954 6090 6092
+ 17 5549
+ 5531 25
= 6094 6095
spec 5124 64 5125
spec 6096 6042 6097
subst 6050 6052 5955 6093 6098
+ 5509 6034
+ 5 6100
+ 5533 6037
+ 17 6102
= 6103 25
= 6102 1
+ 5509 6033
+ 64 6106
+ 5533 6036
+ 5531 6108
= 6109 5549
= 6108 1
+ 5509 5700
+ 5508 6112
+ 5533 5702
+ 5532 6114
= 6115 5556
= 6114 1
+ 5509 5513
+ 5510 6118
+ 5533 5537
+ 5534 6120
= 6121 5563
spec 5589 5513 5590
refl 6119
law 6124
subst 6122 6118 6040 6123 6125
+ 5533 5563
+ 5534 5587
= 6127 6128
+ 4693 8
+ 4693 1
+ 5 6131
= 6130 6132
all 6133
spec 34 5509 809
spec 6134 5510 6135
spec 6129 5513 6136
subst 6117 6119 6041 6126 6137
refl 6113
law 6139
subst 6116 6112 6041 6138 6140
+ 5533 5556
+ 5532 5587
= 6142 6143
spec 6134 5508 6135
spec 6144 5700 6145
subst 6111 6113 6042 6141 6146
refl 6107
law 6148
subst 6110 6106 6042 6147 6149
+ 5533 5549
+ 5531 5587
= 6151 6152
spec 6134 64 6135
spec 6153 6033 6154
subst 6105 6107 6043 6150 6155
refl 6101
law 6157
subst 6104 6100 6043 6156 6158
+ 5957 1
+ 17 5587
= 6160 6161
spec 4771 5509 4772
spec 6162 6034 6163
subst 6039 6101 6044 6159 6164
subst 6039 6044 5955 6099 6165
* 51 5573
* 6025 5573
+ 6167 6168
* 51 5957
* 6029 5957
+ 6170 6171
= 6172 1
+ 5573 6168
+ 5957 6171
= 6175 6160
= 6171 1
+ 5508 5513
+ 5908 6178
+ 5532 5537
+ 5910 6180
= 6181 1
+ 5510 6178
+ 64 6183
+ 5534 6180
+ 5531 6185
= 6186 5549
+ 5534 5556
+ 5532 5563
= 6188 6189
+ 5630 1
+ 5 6191
= 5633 6192
all 6193
spec 34 5510 809
spec 6194 5508 6195
spec 6190 5513 6196
refl 6184
law 6198
subst 6187 6183 6033 6197 6199
spec 5913 6178 5914
subst 6182 6184 6034 6200 6201
* 6024 5573
+ 5918 6203
* 5 5957
* 6028 5957
+ 6205 6206
= 6207 1
+ 5908 6203
+ 5910 6206
= 6210 5911
= 6206 1
* 6024 5
* 6024 5509
+ 6213 6214
* 6028 17
* 6028 5533
+ 6216 6217
= 6218 1
+ 5508 6214
+ 5532 6217
= 6221 5556
= 6217 1
* 112 5509
* 1 6224
* 127 5533
* 5 6226
= 6227 59
= 6226 1
* 348 112
* 5502 127
= 6231 5370
refl 6230
law 6233
subst 6232 348 5509 5929 6234
= 1 6231
* 5502 1
* 127 238
= 6237 6238
all 5392
spec 86 112 809
spec 6240 17 6241
spec 6239 112 6242
subst 6236 6230 6224 6243 6234
subst 6229 6230 5756 6235 6244
subst 6229 5756 5512 5770 6245
refl 6225
law 6247
subst 6228 6224 5512 6246 6248
* 6028 1
* 5 5378
= 6250 6251
spec 85 112 5375
spec 6252 5509 6253
subst 6223 6225 5513 6249 6254
refl 6220
law 6256
subst 6222 6214 5513 6255 6257
+ 1 6217
= 6218 6259
= 6216 1
* 1 148
* 5 146
= 6263 59
spec 5927 5 5928
refl 6262
law 6266
subst 6264 148 5507 6265 6267
spec 6252 5 6253
subst 6261 6262 5508 6268 6269
refl 6215
law 6271
subst 6260 6213 5508 6270 6272
subst 6219 6220 6178 6258 6273
* 6028 25
+ 6216 6250
= 6275 6276
* 17 364
* 6278 8
* 6278 5
* 6278 1
+ 6280 6281
= 6279 6282
all 6283
spec 74 6024 809
spec 6284 5 6285
spec 6277 5509 6286
subst 6212 6215 6178 6274 6287
refl 6209
law 6289
subst 6211 6203 6178 6288 6290
+ 1 6206
= 6207 6292
refl 6204
law 6294
subst 6293 5918 5908 5923 6295
subst 6208 6209 6179 6291 6296
* 6029 1
+ 59 6250
= 6298 6299
spec 79 6024 4945
spec 6300 5573 6301
subst 6177 6204 6179 6297 6302
subst 6177 6179 6034 6202 6303
refl 6174
law 6305
subst 6176 6168 6034 6304 6306
+ 1 6171
= 6172 6308
= 6170 1
* 51 5509
+ 760 6311
* 51 5533
+ 1191 6313
= 6314 1
+ 5 6311
+ 17 6313
= 6317 25
spec 56 5509 809
refl 6316
law 6320
subst 6318 6311 5509 6319 6321
+ 1 6313
= 6314 6323
spec 56 5 809
refl 6312
law 6326
subst 6324 760 5 6325 6327
subst 6315 6316 5573 6322 6328
* 51 25
+ 1191 55
= 6330 6331
* 51 8
+ 760 55
= 6333 6334
all 6335
spec 74 51 809
spec 6336 5 6337
spec 6332 5509 6338
subst 6310 6312 5573 6329 6339
refl 6169
law 6341
subst 6309 6167 5573 6340 6342
subst 6173 6174 6035 6307 6343
* 6030 1
+ 55 6298
= 6345 6346
spec 5037 6025 5038
spec 6347 5573 6348
subst 6032 6169 6035 6344 6349
subst 6032 6035 5955 6166 6350
* 6026 445
* 6030 5503
= 6353 6345
refl 6352
law 6355
subst 6354 445 5573 5933 6356
* 1 5503
= 5504 6358
= 666 1
+ 6025 51
+ 6029 51
= 6362 1
+ 51 6024
+ 1 6364
+ 5 216
+ 51 8
= 6366 6367
spec 34 1 809
spec 33 51 6369
spec 6368 6024 6370
+ 6024 51
+ 1 6372
+ 6028 51
+ 5 6374
= 6375 8
+ 6028 1
+ 1 6028
= 6377 6378
spec 15 6024 809
spec 6379 51 6380
refl 6373
law 6382
subst 6376 6372 6364 6381 6383
+ 6029 1
+ 5 6377
= 6385 6386
spec 22 6024 4814
spec 6387 51 6388
subst 6363 6373 6365 6384 6389
subst 6363 6365 6026 6371 6390
s 6025
= 1 6362
+ 6025 0
s 6394
+ 6029 0
s 6396
= 6397 193
add0 6025
law 6399
refl 6395
law 6401
subst 6398 6394 6025 6400 6402
addS 6025 0
law 6404
subst 6363 6395 6392 6403 6405
refl 6361
law 6407
subst 6393 6361 6392 6406 6408
= 666 193
= 568 1
* 5675 1
* 5014 5
= 6413 1
+ 55 238
+ 760 5731
= 6416 1
+ 1 238
+ 5 5731
= 6419 8
spec 5927 1 5928
refl 6418
law 6422
subst 6420 238 6024 6421 6423
+ 1 5731
= 6416 6425
refl 6415
law 6427
subst 6426 55 1 5437 6428
subst 6417 6418 6025 6424 6429
* 5014 1
+ 55 5378
= 6431 6432
spec 5037 112 5038
spec 6433 1 6434
subst 6414 6415 6025 6430 6435
= 568 64
refl 288
law 6438
subst 6437 283 5675 5901 6439
subst 6411 6412 6025 6436 6440
refl 444
law 6442
subst 6410 288 6025 6441 6443
subst 6360 6392 6361 6409 6444
subst 6360 6361 6026 6391 6445
refl 446
law 6447
subst 6359 444 6026 6446 6448
subst 6023 6352 6027 6357 6449
subst 6023 6027 5955 6351 6450
refl 447
law 6452
subst 6022 446 5955 6451 6453
subst 5506 5956 5519 6021 6454
subst 5506 5519 451 5951 6455
gen 6456
gen 6457
gen 6458
gen 6459
mp 456 5501 6460
intro 6461
imp 423 4210
all 6463
imp 6464 89
all 6465
imp 6466 89
imp 204 6467
all 6468
spec 6468 1 809
spec 92 1 809
mp 92 6470 6471
intro 6472
imp 287 4210
all 6474
imp 6475 89
all 6476
imp 6477 89
imp 379 6478
imp 6468 6479
all 6480
= 7 0
imp 6482 89
all 6483
imp 6484 89
imp 6485 434
all 6486
imp 6487 89
all 6488
imp 6489 89
imp 97 6490
ind 6468
* 6 112
s 6493
* 6494 1
* 303 0
s 6496
= 6495 6497
imp 6498 89
all 6499
imp 6500 89
imp 6485 6501
all 6502
spec 6488 0 809
spec 181 1 809
imp 97 186
imp 2721 6506
= 665 17
imp 6508 89
all 6509
imp 6510 89
imp 108 1287
imp 6511 6512
all 6513
spec 125 193 809
spec 6514 0 6515
spec 6507 1 6516
mp 6485 6517 809
spec 97 1 809
mp 97 6518 6519
mp 180 6505 6520
intro 6521
dne 6522
intro 6523
gen 6524
mp 6503 6504 6525
intro 6526
intro 6527
mp 6491 6492 6528
spec 3383 5 3384
mp 102 6530 3386
mp 379 6531 809
mp 204 809 6532
= 7 561
imp 6534 89
all 6535
imp 6536 89
* 2859 17
s 6538
= 4220 6539
imp 6540 89
all 6541
imp 6542 89
imp 6537 6543
all 6544
imp 6545 89
all 6546
imp 6547 89
* 384 5
= 6549 4432
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
= 113 112
imp 6556 89
all 6557
imp 6558 89
* 514 5
= 6560 4443
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 4201 6567
imp 4371 6568
imp 2857 6569
imp 2850 6570
imp 2369 2907
imp 229 6572
all 6573
* 685 5
s 4468
= 6575 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 379 6583
imp 2988 6584
imp 6574 6585
imp 2903 6586
all 6587
= 216 519
imp 6589 89
all 6590
imp 6591 89
= 59 690
imp 6593 89
all 6594
imp 6595 89
imp 363 6596
imp 229 6597
all 6598
* 718 5
* 2030 1
s 6601
= 6600 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 379 6609
imp 375 6610
imp 6599 6611
imp 6592 6612
all 6613
all 6614
spec 400 112 809
spec 6615 17 6616
spec 6588 17 6617
spec 6571 5 6618
mp 359 6619 809
mp 371 6620 809
spec 92 17 809
mp 6559 6621 6622
mp 740 6623 809
= 7 563
imp 6625 89
all 6626
imp 6627 89
* 4573 17
s 6629
= 4605 6630
imp 6631 89
all 6632
imp 6633 89
imp 6628 6634
all 6635
imp 6636 89
all 6637
imp 6638 89
= 7 892
imp 6640 89
all 6641
imp 6642 89
* 3132 1
* 3163 17
s 6645
= 6644 6646
imp 6647 89
all 6648
imp 6649 89
imp 6643 6650
all 6651
imp 6652 89
all 6653
imp 6654 89
* 127 6630
+ 6656 17
* 4573 6657
s 6658
= 4605 6659
imp 6660 89
all 6661
imp 6662 89
imp 6628 6663
all 6664
* 17 4432
+ 6666 1
spec 6653 6667 809
* 718 1
= 6669 5
imp 6670 89
all 6671
imp 6672 89
s 4683
* 4269 6674
* 112 6674
+ 6676 5
* 2859 6677
s 6678
= 1 6659
* 4573 1
s 6681
* 127 6682
+ 6683 1
* 4573 6684
s 6685
* 4575 6682
= 6686 6687
* 3163 1
s 6689
* 5 6690
+ 6691 1
* 3163 6692
s 6693
* 3163 5
s 6695
* 6696 6690
= 6694 6697
all 6698
spec 411 2859 809
spec 6699 112 6700
spec 6688 5 6701
refl 6679
law 6703
subst 6680 6679 6675 6702 6704
= 1 127
imp 6706 89
* 4575 6630
= 4605 6708
imp 6709 89
all 6710
imp 6711 89
* 3163 364
s 6713
= 6669 6714
imp 6715 89
all 6716
imp 6717 89
* 6714 5
= 6669 6719
imp 6720 89
all 6721
imp 6722 89
imp 6718 6723
= 4525 17
imp 6725 89
all 6726
imp 6727 89
= 4525 69
imp 6729 89
all 6730
imp 6731 89
imp 6728 6732
all 6733
* 193 512
s 6735
spec 249 6736 809
spec 6734 4269 6737
spec 6724 6674 6738
= 7 364
imp 6740 89
all 6741
imp 6742 89
= 6644 6714
imp 6744 89
all 6745
imp 6746 89
imp 4602 6747
spec 6748 1 809
spec 209 127 4153
spec 252 1 809
spec 251 127 6751
mp 6628 6752 809
mp 2201 6750 6753
mp 6707 6754 809
mp 6743 6749 6755
mp 4609 6739 6756
mp 6712 809 6757
intro 6758
* 3163 112
s 6760
* 6714 6761
= 6644 6762
imp 6763 89
all 6764
imp 6765 89
subst 3619 1 127 809 3742
* 892 690
s 6768
* 6769 1
= 6770 5
imp 6771 89
all 6772
imp 6773 89
* 6674 4269
= 1 6708
* 4575 1
* 1 4575
= 6777 6778
spec 66 4269 809
spec 6779 6674 6780
refl 6675
law 6782
subst 6776 6675 6775 6781 6783
* 2000 1
= 6785 6630
imp 6786 89
all 6787
imp 6788 89
= 6770 6761
imp 6790 89
all 6791
imp 6792 89
* 6761 5
= 6770 6794
imp 6795 89
all 6796
imp 6797 89
imp 6793 6798
* 810 723
s 6800
* 6801 1
= 6802 17
imp 6803 89
all 6804
imp 6805 89
= 6802 69
imp 6807 89
all 6808
imp 6809 89
imp 6806 6810
all 6811
spec 249 1971 809
spec 6812 6674 6813
spec 6799 4269 6814
* 1971 17
= 6816 6674
spec 6787 17 809
mp 6817 6818 809
intro 6819
mp 6789 6815 6820
subst 6774 6775 6675 6784 6821
subst 6766 127 1 6767 6822
mp 6712 809 6823
intro 6824
mp 6707 6759 6825
intro 6826
dne 6827
subst 6673 6675 6679 6705 6828
intro 6829
gen 6830
mp 6665 6668 6831
intro 6832
mp 6655 809 6833
intro 6834
gen 6835
mp 6552 809 6836
intro 6837
dne 6838
mp 6639 809 6839
intro 6840
gen 6841
mp 6555 6624 6842
intro 6843
dne 6844
mp 6548 809 6845
intro 6846
gen 6847
mp 6466 6533 6848
intro 6849
dne 6850
intro 6851
intro 6852
gen 6853
mp 6481 6529 6854
mp 6469 6473 6855
intro 6856
intro 6857
gen 6858
gen 6859
mp 443 6462 6860
intro 6861
s 148
* 17 6863
+ 6864 5
* 112 6865
s 6866
= 6867 1
* 17 17
* 5 6869
* 1 6870
* 1 17
+ 6872 5531
+ 6871 6873
+ 51 6874
s 348
* 6876 6863
= 1 6877
= 6877 1
+ 51 5531
+ 51 6872
* 6880 6881
+ 51 5509
+ 51 5507
* 6883 6884
= 6885 1
+ 6871 5531
+ 6881 6887
* 5 5512
+ 6889 5509
+ 6884 6890
= 6891 1
+ 6872 6887
+ 51 6893
+ 5507 6890
+ 51 6895
= 6896 216
+ 6889 1
+ 5507 6898
+ 5507 1
+ 6889 6900
= 6899 6901
+ 980 8
+ 980 1
+ 5 6904
= 6903 6905
all 6906
spec 34 6872 809
spec 6907 6871 6908
spec 6902 5531 6909
refl 6894
law 6911
subst 6897 6893 6874 6910 6912
+ 6884 1
+ 51 6900
= 6914 6915
+ 5033 1
= 6917 6367
all 6918
spec 23 51 809
spec 6919 6872 6920
spec 6916 6887 6921
subst 6892 6894 6875 6913 6922
* 51 6881
* 5531 6881
+ 6924 6925
* 51 6884
* 5509 6884
+ 6927 6928
= 6929 1
+ 6881 6925
+ 6884 6928
= 6932 6914
= 6928 1
+ 5531 6871
+ 5509 1
+ 1 5509
= 6936 6937
spec 15 5531 809
spec 6938 6871 6939
* 5531 6872
+ 5828 6941
* 5509 51
* 5509 5507
+ 6943 6944
= 6945 1
+ 5531 6941
+ 5509 6944
= 6948 6936
= 6944 1
* 1 6869
* 5 6951
* 5 5511
* 17 6953
= 6954 1
* 64 6869
spec 5837 6869 5838
* 59 6869
* 69 5511
* 1 5511
= 6959 6960
= 70 6872
spec 66 5 809
spec 6962 1 6963
refl 6958
law 6965
subst 6961 59 64 6964 6966
= 1 6959
* 148 1
* 112 59
= 6969 6970
all 6971
spec 86 5 809
spec 6972 1 6973
spec 84 6869 6974
subst 6968 6958 6952 6975 6966
subst 6955 6958 6956 6967 6976
subst 6955 6956 6871 6957 6977
* 17 6872
* 5 6979
* 112 5507
* 17 6981
= 6982 70
= 6981 1
* 6872 17
* 5507 1
* 5 238
= 6986 6987
spec 85 17 5375
spec 6988 17 6989
* 70 17
* 148 112
= 6992 6024
= 238 6024
spec 66 17 809
spec 6994 1 6995
refl 6991
law 6997
subst 6993 70 6872 6996 6998
= 1 6992
spec 5767 1 5768
spec 6971 17 7001
subst 7000 6991 6979 7002 6998
subst 6984 6991 6985 6999 7003
subst 6984 6985 6951 6990 7004
refl 6980
law 7006
subst 6983 6979 6951 7005 7007
* 17 238
= 5855 7009
spec 6972 17 6973
spec 7010 6872 7011
subst 6950 6980 6952 7008 7012
subst 6950 6952 6871 6978 7013
refl 6947
law 7015
subst 6949 6941 6871 7014 7016
+ 1 6944
= 6945 7018
spec 53 5531 809
refl 6942
law 7021
subst 7019 5828 5531 7020 7022
subst 6946 6947 6935 7017 7023
* 5509 216
+ 6943 5855
= 7025 7026
* 5533 8
* 5533 5
+ 7029 5761
= 7028 7030
all 7031
spec 74 5531 809
spec 7032 51 7033
spec 7027 6872 7034
subst 6934 6942 6935 7024 7035
subst 6934 6935 6887 6940 7036
refl 6931
law 7038
subst 6933 6925 6887 7037 7039
+ 1 6928
= 6929 7041
= 6927 1
* 51 51
* 51 6872
+ 7044 7045
* 51 5507
+ 7044 7047
= 7048 1
+ 51 7045
+ 51 7047
= 7051 216
spec 56 6872 809
refl 7050
law 7054
subst 7052 7045 6872 7053 7055
+ 1 7047
= 7048 7057
spec 56 51 809
refl 7046
law 7060
subst 7058 7044 51 7059 7061
subst 7049 7050 6881 7056 7062
* 51 216
+ 7044 55
= 7064 7065
spec 6336 51 6337
spec 7066 6872 7067
subst 7043 7046 6881 7063 7068
refl 6926
law 7070
subst 7042 6924 6881 7069 7071
subst 6930 6931 6888 7040 7072
* 6883 1
+ 55 5855
= 7074 7075
spec 5037 5531 5038
spec 7076 6881 7077
subst 6886 6926 6888 7073 7078
subst 6886 6888 6875 6923 7079
* 6880 402
* 6883 6863
= 7082 7074
= 6863 1
+ 6872 51
+ 1 5507
= 6900 7086
spec 15 6872 809
spec 7087 51 7088
s 6872
+ 5507 51
= 1 7091
= 7091 1
+ 6872 0
s 7094
+ 5507 0
s 7096
= 7097 193
add0 6872
law 7099
refl 7095
law 7101
subst 7098 7094 6872 7100 7102
addS 6872 0
law 7104
subst 7093 7095 7090 7103 7105
refl 7085
law 7107
subst 7092 7085 7090 7106 7108
= 6863 193
refl 402
law 7111
subst 7110 70 6872 6996 7112
subst 7084 7090 7085 7109 7113
subst 7084 7085 6881 7089 7114
refl 7081
law 7116
subst 7083 402 6881 7115 7117
* 1 6863
= 6877 7119
= 6876 1
+ 5531 51
spec 6938 51 6939
s 5531
+ 5509 51
= 1 7125
= 7125 1
+ 5531 0
s 7128
+ 5509 0
s 7130
= 7131 193
add0 5531
law 7133
refl 7129
law 7135
subst 7132 7128 5531 7134 7136
addS 5531 0
law 7138
subst 7127 7129 7124 7137 7139
refl 7122
law 7141
subst 7126 7122 7124 7140 7142
= 6876 193
spec 6994 5 6995
refl 407
law 7146
subst 7144 69 5531 7145 7147
subst 7121 7124 7122 7143 7148
subst 7121 7122 6880 7123 7149
refl 408
law 7151
subst 7120 407 6880 7150 7152
subst 6879 7081 6882 7118 7153
subst 6879 6882 6875 7080 7154
subst 6878 408 6875 7155 7152
+ 6874 51
+ 5507 5509
+ 6889 7158
+ 7159 51
= 7160 1
+ 51 6873
+ 6871 7162
+ 6889 216
+ 51 6898
= 7164 7165
* 17 5536
+ 7167 8
+ 7167 1
+ 5 7169
= 7168 7170
all 7171
spec 34 6871 809
spec 7172 51 7173
spec 7166 6873 7174
+ 6873 51
+ 6871 7176
+ 7158 51
+ 6889 7178
= 7179 6898
= 7178 1
+ 6872 6880
+ 5507 216
= 7183 6915
spec 6907 51 6908
spec 7184 5531 7185
+ 6872 7122
+ 5507 7125
= 7188 6900
refl 7187
law 7190
subst 7189 7122 6880 7123 7191
+ 7158 1
+ 5507 6936
= 7193 7194
+ 980 5
+ 7196 1
= 7197 6903
all 7198
spec 23 6872 809
spec 7199 5531 7200
spec 7195 51 7201
subst 7181 7187 7182 7192 7202
subst 7181 7182 7162 7186 7203
refl 7177
law 7205
subst 7180 7176 7162 7204 7206
+ 7159 1
+ 6889 7193
= 7208 7209
+ 7167 5
+ 7211 1
= 7212 7168
all 7213
spec 23 6871 809
spec 7214 6873 7215
spec 7210 51 7216
subst 7161 7177 7163 7207 7217
subst 7161 7163 6875 7175 7218
s 6874
= 1 7160
+ 6874 0
s 7222
+ 7159 0
s 7224
= 7225 193
add0 6874
law 7227
refl 7223
law 7229
subst 7226 7222 6874 7228 7230
addS 6874 0
law 7232
subst 7161 7223 7220 7231 7233
refl 7157
law 7235
subst 7221 7157 7220 7234 7236
= 6867 193
= 6866 1
* 1 5531
+ 7240 5
+ 1 7241
* 17 7242
* 5 5509
+ 7244 17
+ 5 7245
* 112 7246
= 7247 1
* 17 7241
+ 70 7249
* 112 7245
+ 148 7251
= 7252 1
+ 6872 7249
+ 5507 7251
= 7255 6900
= 7251 1
* 17 7240
+ 7258 69
* 112 7244
+ 7260 348
= 7261 1
+ 6871 69
+ 6889 348
= 7264 6898
refl 7263
law 7266
subst 7265 69 5531 7145 7267
+ 1 348
= 7261 7269
= 7260 1
* 17 5531
* 1 7272
* 5 6224
= 7274 59
= 6224 1
* 5531 17
spec 7010 17 7011
* 69 17
= 6230 6024
refl 7279
law 7281
subst 7280 69 5531 7145 7282
= 1 6230
* 348 1
* 112 70
= 7285 7286
spec 5767 5 5768
spec 7287 17 7288
subst 7284 7279 7272 7289 7282
subst 7276 7279 7277 7283 7290
subst 7276 7277 6870 7278 7291
refl 7273
law 7293
subst 7275 7272 6870 7292 7294
* 6872 5531
spec 6988 5531 6989
* 70 5531
* 148 5509
= 7299 5510
refl 7298
law 7301
subst 7300 70 6872 6996 7302
= 1 7299
spec 6971 5531 7001
subst 7304 7298 7258 7305 7302
subst 7271 7298 7296 7303 7306
subst 7271 7296 7273 7297 7307
subst 7271 7273 6871 7295 7308
refl 7259
law 7310
subst 7270 7258 6871 7309 7311
subst 7262 7263 6887 7268 7312
+ 7244 1
* 112 7314
+ 7260 238
= 7315 7316
spec 5734 7240 5735
spec 7317 5 7318
subst 7257 7259 6887 7313 7319
refl 7254
law 7321
subst 7256 7249 6887 7320 7322
+ 1 7251
= 7252 7324
refl 7250
law 7326
subst 7325 70 6872 6996 7327
subst 7253 7254 6893 7323 7328
spec 5734 1 5735
spec 4881 7241 7330
subst 7248 7250 6893 7329 7331
subst 7248 6893 6874 6910 7332
= 6866 238
= 6865 1
+ 7241 1
+ 7245 5
= 7337 1
+ 7240 13
+ 7244 8
+ 5 7314
= 7340 7341
* 17 5533
+ 7343 8
+ 7343 1
+ 5 7345
= 7344 7346
all 7347
spec 34 7240 809
spec 7348 1 7349
spec 7342 5 7350
+ 7240 8
+ 7244 18
= 7353 7314
refl 7352
law 7355
subst 7354 8 13 5082 7356
+ 7245 1
+ 7244 25
= 7358 7359
+ 7343 5
+ 7361 1
= 7362 7344
all 7363
spec 23 7240 809
spec 7364 5 7365
spec 7360 1 7366
subst 7338 7352 7339 7357 7367
subst 7338 7339 7242 7351 7368
= 6865 13
= 6864 1
* 5 6881
* 17 6884
= 7373 1
+ 5 7240
spec 4179 7240 4180
* 5 6872
+ 4865 7377
* 17 5507
+ 4868 7379
= 7380 1
+ 5 7377
+ 17 7379
= 7383 25
= 7379 1
* 64 17
spec 5837 17 5838
* 59 17
* 69 112
= 7389 6024
refl 7388
law 7391
subst 7390 59 64 6964 7392
= 1 7389
spec 84 17 6974
subst 7394 7388 7377 7395 7392
subst 7385 7388 7386 7393 7396
subst 7385 7386 7240 7387 7397
refl 7382
law 7399
subst 7384 7377 7240 7398 7400
+ 1 7379
= 7380 7402
refl 7378
law 7404
subst 7403 4865 5 4891 7405
subst 7381 7382 7375 7401 7406
spec 4898 6872 4899
subst 7374 7378 7375 7407 7408
subst 7374 7375 7241 7376 7409
= 6864 70
refl 403
law 7412
subst 7411 402 6881 7115 7413
subst 7371 7372 7241 7410 7414
refl 404
law 7416
subst 7370 403 7241 7415 7417
subst 7335 7336 7242 7369 7418
refl 405
law 7420
subst 7334 404 7242 7419 7421
subst 7239 7243 6874 7333 7422
refl 406
law 7424
subst 7238 405 6874 7423 7425
subst 6868 7220 7157 7237 7426
subst 6868 7157 6875 7219 7427
subst 6868 6875 408 7156 7428
gen 7429
gen 7430
gen 7431
mp 412 6862 7432
intro 7433
* 1302 5
* 1971 1
s 7436
= 7435 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
= 58 364
imp 7445 89
all 7446
spec 2856 193 809
spec 220 1 809
mp 220 7448 7449
= 113 127
imp 7451 89
all 7452
imp 7453 89
imp 635 186
imp 2683 7455
spec 6514 17 6515
spec 7456 112 7457
+ 193 5
= 7459 17
spec 421 5 809
+ 6 17
= 7462 1
+ 51 13
+ 168 5
= 1 7465
= 7465 1
+ 51 17
+ 7468 5
= 7469 1
+ 51 18
= 7471 216
refl 6367
law 7473
subst 7472 8 13 5082 7474
+ 7468 1
+ 51 25
= 7476 7477
spec 6919 5 6920
spec 7478 1 7479
subst 7470 6367 7464 7475 7480
= 7465 13
= 168 1
+ 5 51
spec 4179 51 4180
+ 17 51
= 1 7486
= 7486 1
+ 5 0
s 7489
+ 17 0
s 7491
= 7492 193
add0 5
law 7494
refl 7490
law 7496
subst 7493 7489 5 7495 7497
addS 5 0
law 7499
subst 7488 7490 6 7498 7500
refl 7484
law 7502
subst 7487 7484 6 7501 7503
subst 7483 7484 5033 7485 7504
refl 7
law 7506
subst 7482 6 5033 7505 7507
subst 7467 6917 7464 7481 7508
subst 7466 7 7464 7509 7507
+ 216 5
spec 6919 1 6920
spec 6918 5 7512
= 7462 42
= 6 1
+ 1 51
spec 15 1 809
spec 14 51 7517
= 1 7484
= 7484 1
+ 1 0
s 7521
= 7490 193
add0 1
law 7524
refl 7522
law 7526
subst 7523 7521 1 7525 7527
addS 1 0
law 7529
subst 7520 7522 193 7528 7530
refl 7516
law 7532
subst 7519 7516 193 7531 7533
subst 7515 7516 216 7518 7534
refl 7459
law 7536
subst 7514 193 216 7535 7537
subst 7463 7511 7464 7513 7538
subst 7463 7464 7 7510 7539
subst 7463 7 17 809 7540
mp 7460 7461 7541
intro 7542
mp 423 7458 7543
mp 7454 7544 809
mp 4201 7450 7545
* 3010 5
s 6785
= 7547 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
* 1302 1
* 1301 1301
* 1301 7557
s 7558
= 7556 7559
imp 7560 89
all 7561
= 216 1301
imp 7563 89
all 7564
imp 7565 89
spec 346 380 809
= 216 568
imp 7568 89
all 7569
imp 7570 89
imp 229 7571
imp 4379 7572
spec 236 168 809
spec 7573 364 7574
mp 4375 7575 4410
mp 2903 7576 809
mp 7566 7567 7577
* 563 690
s 7579
* 7580 5
s 6770
= 7581 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
* 561 17
* 561 3009
* 7590 7591
+ 7592 5
* 3010 7593
= 7594 7548
imp 7595 89
all 7596
imp 7597 89
* 283 5
* 283 1301
* 7599 7600
+ 7601 1
spec 7587 7602 809
* 1302 7602
* 1971 7601
s 7605
= 7604 7606
spec 7596 7601 809
= 7594 1
* 1302 7601
+ 7610 7556
* 3010 7592
+ 7612 7547
= 7613 1
+ 7610 7559
* 3009 3009
* 3009 7616
s 7617
+ 7612 7618
= 7619 1
* 513 7601
s 7621
+ 7610 7622
* 1884 7592
s 7624
+ 7612 7625
= 7626 1
+ 1302 513
* 7628 7601
s 7629
+ 3010 1884
* 7631 7592
s 7632
* 1 7592
s 7634
= 7633 7635
= 1 2000
= 2000 1
+ 283 168
* 7639 512
s 7640
+ 561 283
* 7642 519
s 7643
= 7644 1
+ 1301 513
s 7646
= 1 7631
+ 3010 1
+ 3009 1
s 7650
= 7649 7651
spec 11 1301 809
spec 7652 513 7653
refl 7628
law 7655
subst 7648 7628 7647 7654 7656
= 7644 193
* 7642 1
+ 571 288
= 7659 7660
+ 563 5
* 7662 1
+ 3615 59
= 7663 7664
all 7665
spec 80 283 809
spec 7666 168 7667
spec 7661 512 7668
refl 7641
law 7670
subst 7658 7640 7646 7669 7671
subst 7645 7647 7628 7657 7672
* 1 519
s 7674
= 2000 7675
+ 283 17
s 7677
= 1 7642
addS 283 17
law 7680
refl 7639
law 7682
subst 7679 7639 7678 7681 7683
= 563 193
+ 561 112
= 1 7686
refl 7677
law 7688
subst 7687 7677 127 809 7689
refl 561
law 7691
subst 7685 127 7677 7690 7692
subst 5045 7678 7639 7684 7693
refl 1971
law 7695
subst 7676 561 7639 7694 7696
subst 7638 7641 7628 7673 7697
subst 7637 1971 7628 7698 7696
refl 7630
law 7700
subst 7636 7628 1971 7699 7701
+ 7610 7621
s 7703
+ 7612 7624
s 7705
= 7706 193
= 1 7632
* 7631 1
* 3010 1
* 1884 1
+ 7710 7711
= 7709 7712
+ 7580 5
* 7714 1
* 7580 1
+ 7716 59
= 7715 7717
all 7718
spec 80 1302 809
spec 7719 513 7720
spec 7713 7601 7721
refl 7629
law 7723
subst 7708 7629 7703 7722 7724
refl 7704
law 7726
subst 7707 7703 7629 7725 7727
addS 7610 7621
law 7729
subst 7627 7704 7630 7728 7730
subst 7627 7630 7606 7702 7731
+ 7612 193
= 7619 7733
= 1 7624
= 7624 1
* 168 7599
* 512 7600
* 7737 7738
* 519 7591
* 1 7740
= 7741 7617
* 283 7590
= 1 7743
= 7743 1
* 168 5
* 283 7746
* 283 17
* 561 7748
= 7749 571
refl 7747
law 7751
subst 7750 7746 512 809 7752
+ 7244 5507
+ 5531 7754
+ 5 7755
= 1 7749
= 7749 1
+ 5 5531
* 5675 7759
* 5014 5514
= 7761 1
+ 7759 7754
+ 5514 1
+ 17 6936
= 7764 7765
spec 4771 5531 4772
spec 7766 7754 7767
* 51 7759
* 112 7759
+ 7769 7770
* 51 5514
* 127 5514
+ 7772 7773
= 7774 1
+ 7759 7770
+ 5514 7773
= 7777 7764
= 7773 1
+ 5507 7244
+ 1 980
= 6904 7781
spec 15 5507 809
spec 7782 7244 7783
* 112 5531
+ 148 7785
* 127 5509
+ 146 7787
= 7788 1
+ 5507 7785
+ 980 7787
= 7791 6904
= 7787 1
* 5 348
* 17 5502
= 7795 70
refl 7794
law 7797
subst 7796 348 5509 5929 7798
* 5507 17
* 980 1
* 17 5378
= 7801 7802
spec 6972 112 6973
spec 7803 17 7804
* 148 17
* 146 112
= 7807 6024
refl 7806
law 7809
subst 7808 148 5507 6265 7810
= 1 7807
* 146 1
* 127 70
= 7813 7814
spec 6240 5 6241
spec 7815 17 7816
subst 7812 7806 7785 7817 7810
subst 7793 7806 7800 7811 7818
subst 7793 7800 7794 7805 7819
subst 7793 7794 7244 7799 7820
refl 7790
law 7822
subst 7792 7785 7244 7821 7823
+ 1 7787
= 7788 7825
refl 7786
law 7827
subst 7826 148 5507 6265 7828
subst 7789 7790 7780 7824 7829
* 127 25
+ 146 5378
= 7831 7832
* 364 8
+ 5380 5030
= 7834 7835
all 7836
spec 74 112 809
spec 7837 5 7838
spec 7833 5531 7839
subst 7779 7786 7780 7830 7840
subst 7779 7780 7754 7784 7841
refl 7776
law 7843
subst 7778 7770 7754 7842 7844
+ 1 7773
= 7774 7846
= 7772 1
* 51 5531
+ 760 7849
+ 1191 6311
= 7851 1
+ 5 7849
+ 17 6311
= 7854 25
spec 56 5531 809
refl 7853
law 7857
subst 7855 7849 5531 7856 7858
+ 1 6311
= 7851 7860
refl 7850
law 7862
subst 7861 760 5 6325 7863
subst 7852 7853 7759 7859 7864
spec 6332 5531 6338
subst 7848 7850 7759 7865 7866
refl 7771
law 7868
subst 7847 7769 7759 7867 7869
subst 7775 7776 7763 7845 7870
spec 6433 7759 6434
subst 7762 7771 7763 7871 7872
subst 7762 7763 7756 7768 7873
* 5675 7746
* 5014 7748
= 7876 6431
= 7748 1
* 7468 5
* 5675 17
= 7880 1
+ 760 69
+ 1191 348
= 7883 1
+ 5 69
+ 17 348
= 7886 25
refl 7885
law 7888
subst 7887 69 5531 7145 7889
= 7883 7269
refl 7882
law 7892
subst 7891 760 5 6325 7893
subst 7884 7885 7759 7890 7894
= 6412 6415
spec 5037 17 5038
spec 7896 5 7897
subst 7881 7882 7759 7895 7898
= 7748 6872
= 283 1
spec 2486 51 2487
= 1 5883
= 5883 1
= 5888 193
add0 17
law 7906
refl 7492
law 7908
subst 7905 7491 17 7907 7909
addS 17 0
law 7911
subst 7904 7492 168 7910 7912
refl 7486
law 7914
subst 7903 7486 168 7913 7915
subst 7901 7486 7468 7902 7916
refl 7746
law 7918
subst 7900 168 7468 7917 7919
subst 7878 7879 7759 7899 7920
refl 7875
law 7922
subst 7877 7746 7759 7921 7923
* 1 7748
= 7749 7925
subst 7926 283 5675 5901 7752
subst 7758 7875 7760 7924 7927
subst 7758 7760 7756 7874 7928
subst 7757 7747 7756 7929 7752
+ 5 5507
* 7468 7931
+ 17 980
* 5675 7933
= 7934 1
+ 5531 7244
+ 7931 7936
+ 5509 7343
+ 7933 7938
= 7939 1
+ 5507 7936
+ 5 7941
+ 980 7938
+ 17 7943
= 7944 25
= 7943 1
+ 5531 7780
+ 980 7343
+ 5509 7948
= 7949 6936
refl 7947
law 7951
subst 7950 7780 7754 7784 7952
+ 980 6936
+ 5509 6904
= 7954 7955
+ 5646 8
+ 5646 1
+ 5 7958
= 7957 7959
all 7960
spec 34 5507 809
spec 7961 5531 7962
spec 7956 7244 7963
subst 7946 7947 7755 7953 7964
refl 7942
law 7966
subst 7945 7941 7755 7965 7967
+ 7933 1
+ 17 6904
= 7969 7970
spec 4771 5507 4772
spec 7971 7936 7972
subst 7940 7942 7756 7968 7973
* 51 7931
* 17 7931
+ 7975 7976
* 51 7933
* 112 7933
+ 7978 7979
= 7980 1
+ 7931 7976
+ 7933 7979
= 7983 7969
= 7979 1
+ 69 7379
* 112 980
+ 348 7987
= 7988 1
+ 5531 7379
+ 5509 7987
= 7991 6936
= 7987 1
* 5531 112
spec 7010 112 7011
* 348 127
= 7996 5370
refl 7389
law 7998
subst 7997 69 5531 7145 7999
= 1 7996
spec 7287 112 7288
subst 8001 7389 7379 8002 7999
subst 7993 7389 7994 8000 8003
subst 7993 7994 7244 7995 8004
refl 7990
law 8006
subst 7992 7379 7244 8005 8007
+ 1 7987
= 7988 8009
refl 7986
law 8011
subst 8010 69 5531 7145 8012
subst 7989 7990 7936 8008 8013
* 112 25
+ 348 238
= 8015 8016
spec 5734 5 5735
spec 8017 5507 8018
subst 7985 7986 7936 8014 8019
refl 7982
law 8021
subst 7984 7976 7936 8020 8022
+ 1 7979
= 7980 8024
= 7978 1
+ 760 7047
* 51 980
+ 1191 8028
= 8029 1
+ 5 7047
+ 17 8028
= 8032 25
spec 56 5507 809
refl 8031
law 8035
subst 8033 7047 5507 8034 8036
+ 1 8028
= 8029 8038
refl 8027
law 8040
subst 8039 760 5 6325 8041
subst 8030 8031 7931 8037 8042
spec 6332 5507 6338
subst 8026 8027 7931 8043 8044
refl 7977
law 8046
subst 8025 7975 7931 8045 8047
subst 7981 7982 7937 8023 8048
spec 7896 7931 7897
subst 7935 7977 7937 8049 8050
subst 7935 7937 7756 7974 8051
* 7468 7599
* 5675 7590
= 8054 6412
= 7590 1
* 5675 5
* 5014 17
= 8058 1
+ 760 148
+ 1191 146
= 8061 1
+ 5 148
+ 17 146
= 8064 25
refl 8063
law 8066
subst 8065 148 5507 6265 8067
+ 1 146
= 8061 8069
refl 8060
law 8071
subst 8070 760 5 6325 8072
subst 8062 8063 7931 8068 8073
spec 6433 5 6434
subst 8059 8060 7931 8074 8075
= 7590 6872
refl 7599
law 8078
subst 8077 283 5675 5901 8079
subst 8056 8057 7931 8076 8080
refl 8053
law 8082
subst 8055 7599 7931 8081 8083
* 1 7590
= 7743 8085
refl 7737
law 8087
subst 8086 168 7468 7917 8088
subst 7745 8053 7932 8084 8089
subst 7745 7932 7756 8052 8090
subst 7745 7756 7747 7930 8091
subst 7745 7747 1301 7753 8092
subst 7744 7737 1301 8093 8088
* 3009 1
= 8095 7617
= 1 7740
= 7740 1
* 512 283
* 8099 1301
* 519 561
* 8101 3009
* 1 3009
= 8102 8103
* 519 1
= 8105 7674
spec 66 512 809
spec 8106 283 8107
refl 8100
law 8109
subst 8104 8099 1301 8108 8110
= 1 8102
* 8101 1
* 519 571
= 8113 8114
* 690 5
* 8116 1
* 690 59
= 8117 8118
all 8119
spec 86 512 809
spec 8120 283 8121
spec 8115 1301 8122
subst 8112 8100 7738 8123 8110
subst 8098 8100 7557 8111 8124
refl 7738
law 8126
subst 8097 7738 7557 8125 8127
refl 7558
law 8129
subst 8096 7557 7738 8128 8130
subst 7742 1301 7737 8094 8131
* 7590 1
* 1884 8133
* 7743 8105
= 8134 8135
* 1930 59
* 690 1
* 568 8138
= 8137 8139
all 8140
* 3611 59
* 2155 70
= 8142 8143
all 8144
all 8145
spec 354 168 809
spec 8146 512 8147
spec 8141 7599 8148
spec 8136 7600 8149
subst 7736 7739 7558 8132 8150
refl 7621
law 8152
subst 7735 7621 7558 8151 8153
refl 7615
law 8155
subst 7734 7558 7621 8154 8156
subst 7620 7623 7606 7732 8157
+ 7612 1
= 7613 8159
refl 7611
law 8161
subst 8160 7556 7559 809 8162
subst 7614 7615 7606 8158 8163
+ 7592 1
* 3010 8165
+ 7612 7710
= 8166 8167
* 7580 8
+ 7581 7716
= 8169 8170
all 8171
spec 74 1302 809
spec 8172 7601 8173
spec 8168 1 8174
subst 7609 7611 7606 8164 8175
mp 7607 7608 8176
intro 8177
mp 7598 7603 8178
intro 8179
mp 7589 809 8180
intro 8181
gen 8182
mp 7562 7578 8183
intro 8184
dne 8185
mp 7555 809 8186
intro 8187
gen 8188
mp 7447 7546 8189
intro 8190
dne 8191
mp 7444 809 8192
intro 8193
gen 8194
mp 378 809 8195
intro 8196
dne 8197
intro 8198
intro 8199
intro 8200
intro 8201
gen 8202
gen 8203
gen 8204
gen 8205
mp 401 7434 8206
intro 8207
* 5502 69
= 8209 1
* 112 83
* 112 69
* 127 8212
= 8213 1
* 112 5836
* 146 148
= 1 8216
spec 7815 70 7816
refl 350
law 8219
subst 8217 350 8215 8218 8220
= 8213 5378
= 8212 1
* 17 148
= 1 8224
= 8224 1
= 8224 70
refl 5836
law 8228
subst 8227 70 6872 6996 8229
subst 8226 7377 7240 7398 8230
subst 8225 5836 7240 8231 8229
* 17 64
= 7785 1
* 1 69
= 7794 59
refl 8235
law 8237
subst 8236 69 5531 7145 8238
* 6872 5
spec 6988 5 6989
* 70 5
= 7806 6872
refl 8242
law 8244
subst 8243 70 6872 6996 8245
= 1 7806
spec 6971 5 7001
subst 8247 8242 8233 8248 8245
subst 8234 8242 8240 8246 8249
subst 8234 8240 8235 8241 8250
subst 8234 8235 7240 8239 8251
= 8212 238
refl 83
law 8254
subst 8253 59 64 6964 8255
subst 8223 8233 7240 8252 8256
subst 8223 7240 5836 8232 8257
refl 8211
law 8259
subst 8222 83 5836 8258 8260
subst 8214 8215 350 8221 8261
spec 6239 59 6242
subst 8210 8211 350 8262 8263
gen 8264
gen 8265
gen 8266
gen 8267
mp 355 8208 8268
intro 8269
spec 337 1 809
mp 229 8271 809
* 168 1
* 17 6869
s 8274
= 8273 8275
imp 8276 89
all 8277
imp 8278 89
s 59
* 6 8280
= 8281 341
spec 8277 8280 809
s 64
* 193 8284
* 1 1
* 1 8286
s 8287
= 8285 8288
subst 1572 5 193 809 1574
* 6 5
s 8291
* 1556 8292
= 8293 1
+ 8286 8287
+ 8286 8295
+ 8286 8296
+ 1 8297
+ 1 8298
+ 1 8299
+ 51 8300
+ 51 8301
* 193 193
* 193 8303
s 8304
* 6 6
* 6 8306
s 8307
= 1 8308
= 8308 1
+ 8301 51
+ 339 340
+ 339 8312
+ 339 8313
+ 5 8314
+ 5 8315
+ 5 8316
+ 51 8317
+ 8318 51
= 8319 1
+ 8300 51
+ 51 8321
+ 8317 51
+ 51 8323
= 8324 216
= 8323 1
+ 51 8299
+ 1 8327
spec 6368 8299 6370
+ 8299 51
+ 1 8330
+ 8316 51
+ 5 8332
= 8333 8
= 8332 1
+ 51 8298
+ 1 8336
spec 6368 8298 6370
+ 8298 51
+ 1 8339
+ 8315 51
+ 5 8341
= 8342 8
= 8341 1
+ 51 8297
+ 1 8345
spec 6368 8297 6370
+ 8297 51
+ 1 8348
+ 8314 51
+ 5 8350
= 8351 8
= 8350 1
+ 51 8296
+ 8286 8354
+ 339 216
+ 339 1
+ 51 8357
= 8356 8358
+ 6869 8
+ 6869 1
+ 5 8361
= 8360 8362
all 8363
spec 34 8286 809
spec 8364 51 8365
spec 8359 8296 8366
+ 8296 51
+ 8286 8368
+ 8313 51
+ 339 8370
= 8371 8357
= 8370 1
+ 51 8295
+ 8286 8374
spec 8359 8295 8366
+ 8295 51
+ 8286 8377
+ 8312 51
+ 339 8379
= 8380 8357
= 8379 1
+ 51 8287
+ 8286 8383
spec 8359 8287 8366
+ 8287 51
+ 8286 8386
+ 340 51
+ 339 8388
= 8389 8357
+ 340 1
+ 1 340
= 8391 8392
spec 15 8287 809
spec 8393 51 8394
refl 8387
law 8396
subst 8390 8386 8383 8395 8397
+ 8312 1
+ 339 8391
= 8399 8400
+ 6869 5
+ 8402 1
= 8403 8360
all 8404
spec 23 8286 809
spec 8405 8287 8406
spec 8401 51 8407
subst 8382 8387 8384 8398 8408
subst 8382 8384 8374 8385 8409
refl 8378
law 8411
subst 8381 8377 8374 8410 8412
+ 8313 1
+ 339 8399
= 8414 8415
spec 8405 8295 8406
spec 8416 51 8417
subst 8373 8378 8375 8413 8418
subst 8373 8375 8354 8376 8419
refl 8369
law 8421
subst 8372 8368 8354 8420 8422
+ 8314 1
+ 339 8414
= 8424 8425
spec 8405 8296 8406
spec 8426 51 8427
subst 8353 8369 8355 8423 8428
subst 8353 8355 8345 8367 8429
refl 8349
law 8431
subst 8352 8348 8345 8430 8432
+ 8315 1
+ 5 8424
= 8434 8435
spec 22 8297 4814
spec 8436 51 8437
subst 8344 8349 8346 8433 8438
subst 8344 8346 8336 8347 8439
refl 8340
law 8441
subst 8343 8339 8336 8440 8442
+ 8316 1
+ 5 8434
= 8444 8445
spec 22 8298 4814
spec 8446 51 8447
subst 8335 8340 8337 8443 8448
subst 8335 8337 8327 8338 8449
refl 8331
law 8451
subst 8334 8330 8327 8450 8452
+ 8317 1
+ 5 8444
= 8454 8455
spec 22 8299 4814
spec 8456 51 8457
subst 8326 8331 8328 8453 8458
subst 8326 8328 8301 8329 8459
refl 8322
law 8461
subst 8325 8321 8301 8460 8462
+ 8318 1
+ 51 8454
= 8464 8465
spec 6919 8300 6920
spec 8466 51 8467
subst 8320 8322 8302 8463 8468
s 8301
= 1 8319
+ 8301 0
s 8472
+ 8318 0
s 8474
= 8475 193
add0 8301
law 8477
refl 8473
law 8479
subst 8476 8472 8301 8478 8480
addS 8301 0
law 8482
subst 8320 8473 8470 8481 8483
refl 8311
law 8485
subst 8471 8311 8470 8484 8486
= 8308 193
= 8307 1
+ 1 8286
+ 1 8490
+ 51 8491
* 216 8492
+ 5 339
+ 5 8494
+ 51 8495
* 5033 8496
= 8497 1
+ 1 8296
+ 8492 8499
+ 5 8313
+ 8496 8501
= 8502 1
+ 8491 8499
+ 51 8504
+ 8495 8501
+ 51 8506
= 8507 216
= 8506 1
+ 8490 8499
+ 1 8510
+ 8494 8501
+ 5 8512
= 8513 8
= 8512 1
+ 8286 8499
+ 1 8516
+ 339 8501
+ 5 8518
= 8519 8
+ 339 8
+ 5 8357
= 8521 8522
spec 8364 1 8365
spec 8523 8296 8524
refl 8517
law 8526
subst 8520 8516 8298 8525 8527
+ 8494 1
= 8529 8522
spec 22 8286 4814
spec 8530 8499 8531
subst 8515 8517 8299 8528 8532
refl 8511
law 8534
subst 8514 8510 8299 8533 8535
+ 8495 1
+ 5 8529
= 8537 8538
spec 22 8490 4814
spec 8539 8499 8540
subst 8509 8511 8300 8536 8541
refl 8505
law 8543
subst 8508 8504 8300 8542 8544
+ 8496 1
+ 51 8537
= 8546 8547
spec 6919 8491 6920
spec 8548 8499 8549
subst 8503 8505 8301 8545 8550
* 51 8492
* 1 8492
+ 8552 8553
* 51 8496
* 5 8496
+ 8555 8556
= 8557 1
+ 8492 8553
+ 8496 8556
= 8560 8546
= 8556 1
* 1 8491
+ 52 8563
* 5 8495
+ 4865 8565
= 8566 1
+ 1 8563
+ 5 8565
= 8569 8
= 8565 1
* 1 8490
+ 8286 8572
* 5 8494
+ 339 8574
= 8575 8357
* 5 8
+ 339 59
= 8577 8578
spec 73 1 4919
spec 8579 8286 8580
refl 8573
law 8582
subst 8576 8572 8295 8581 8583
spec 8579 8490 8580
subst 8571 8573 8296 8584 8585
refl 8568
law 8587
subst 8570 8563 8296 8586 8588
+ 1 8565
= 8566 8590
refl 8564
law 8592
subst 8591 52 1 4927 8593
subst 8567 8568 8499 8589 8594
spec 4934 8491 4935
subst 8562 8564 8499 8595 8596
refl 8559
law 8598
subst 8561 8553 8499 8597 8599
+ 1 8556
= 8557 8601
= 8555 1
* 51 8491
+ 7044 8604
* 51 8495
+ 7044 8606
= 8607 1
+ 51 8604
+ 51 8606
= 8610 216
= 8606 1
* 51 8490
+ 55 8613
* 51 8494
+ 760 8615
= 8616 1
+ 1 8613
+ 5 8615
= 8619 8
= 8615 1
* 51 8286
+ 55 8622
* 51 339
+ 760 8624
= 8625 1
+ 1 8622
+ 5 8624
= 8628 8
spec 56 8286 809
refl 8627
law 8631
subst 8629 8622 8286 8630 8632
+ 1 8624
= 8625 8634
refl 8623
law 8636
subst 8635 55 1 5437 8637
subst 8626 8627 8490 8633 8638
spec 6336 1 6337
spec 6335 8286 8640
subst 8621 8623 8490 8639 8641
refl 8618
law 8643
subst 8620 8613 8490 8642 8644
+ 1 8615
= 8616 8646
refl 8614
law 8648
subst 8647 55 1 5437 8649
subst 8617 8618 8491 8645 8650
spec 6335 8490 8640
subst 8612 8614 8491 8651 8652
refl 8609
law 8654
subst 8611 8604 8491 8653 8655
+ 1 8606
= 8607 8657
refl 8605
law 8659
subst 8658 7044 51 7059 8660
subst 8608 8609 8492 8656 8661
spec 7066 8491 7067
subst 8603 8605 8492 8662 8663
refl 8554
law 8665
subst 8602 8552 8492 8664 8666
subst 8558 8559 8500 8600 8667
spec 5037 1 5038
spec 5036 8492 8669
subst 8498 8554 8500 8668 8670
subst 8498 8500 8301 8551 8671
* 216 8303
* 5033 8306
= 8674 5034
= 8306 1
* 216 216
* 5033 5033
= 8678 1
+ 216 8490
spec 6918 8490 7512
* 1 216
+ 7064 8682
* 51 5033
* 5 5033
+ 8684 8685
= 8686 1
+ 216 8682
+ 5033 8685
= 8689 6917
= 8685 1
+ 52 8286
+ 4865 339
+ 1 339
= 8693 8694
refl 8692
law 8696
subst 8695 52 1 4927 8697
spec 4934 1 4935
subst 8691 8692 8490 8698 8699
refl 8688
law 8701
subst 8690 8682 8490 8700 8702
+ 1 8685
= 8686 8704
= 8684 1
+ 7044 760
= 8707 1
+ 51 55
+ 51 760
= 8710 216
refl 8709
law 8712
subst 8711 55 1 5437 8713
+ 1 760
= 8707 8715
refl 7065
law 8717
subst 8716 7044 51 7059 8718
subst 8708 8709 216 8714 8719
spec 7066 1 7067
subst 8706 7065 216 8720 8721
refl 8683
law 8723
subst 8705 7064 216 8722 8724
subst 8687 8688 8680 8703 8725
spec 5036 216 8669
subst 8679 8683 8680 8726 8727
subst 8679 8680 8492 8681 8728
* 216 193
* 5033 6
= 8731 5034
refl 8730
law 8733
subst 8732 193 216 7535 8734
* 1 6
= 8306 8736
refl 8303
law 8738
subst 8737 193 216 7535 8739
subst 8676 8730 8677 8735 8740
subst 8676 8677 8492 8729 8741
refl 8673
law 8743
subst 8675 8303 8492 8742 8744
* 1 8306
= 8307 8746
refl 8304
law 8748
subst 8747 193 216 7535 8749
subst 8489 8673 8493 8745 8750
subst 8489 8493 8301 8672 8751
refl 8305
law 8753
subst 8488 8304 8301 8752 8754
subst 8310 8470 8311 8487 8755
subst 8310 8311 8302 8469 8756
subst 8309 8305 8302 8757 8754
+ 51 216
+ 51 8490
* 8759 8760
+ 51 5033
+ 51 8494
* 8762 8763
= 8764 1
+ 1 8499
+ 51 8766
+ 8760 8767
+ 5 8501
+ 51 8769
+ 8763 8770
= 8771 1
+ 8490 8767
+ 51 8773
+ 8494 8770
+ 51 8775
= 8776 216
= 8775 1
+ 8286 8767
+ 1 8779
+ 339 8770
+ 5 8781
= 8782 8
= 8781 1
+ 8286 8766
+ 51 8785
+ 339 8769
+ 51 8787
= 8788 216
= 8787 1
spec 8523 8499 8524
subst 8790 8517 8299 8528 8791
refl 8786
law 8793
subst 8789 8785 8299 8792 8794
spec 8359 8766 8366
subst 8784 8786 8327 8795 8796
refl 8780
law 8798
subst 8783 8779 8327 8797 8799
spec 8530 8767 8531
subst 8778 8780 8328 8800 8801
subst 8778 8328 8301 8329 8802
refl 8774
law 8804
subst 8777 8773 8301 8803 8805
+ 8763 1
+ 51 8529
= 8807 8808
spec 6919 8490 6920
spec 8809 8767 8810
subst 8772 8774 8302 8806 8811
* 51 8760
* 216 8760
+ 8813 8814
* 51 8763
* 5033 8763
+ 8816 8817
= 8818 1
+ 8760 8814
+ 8763 8817
= 8821 8807
= 8817 1
+ 1 8295
+ 8760 8824
+ 5 8312
+ 8763 8826
= 8827 1
+ 8490 8824
+ 51 8829
+ 8494 8826
+ 51 8831
= 8832 216
= 8831 1
+ 8286 8824
+ 1 8835
+ 339 8826
+ 5 8837
= 8838 8
spec 8523 8295 8524
refl 8836
law 8841
subst 8839 8835 8499 8840 8842
spec 8530 8824 8531
subst 8834 8836 8766 8843 8844
refl 8830
law 8846
subst 8833 8829 8766 8845 8847
spec 8809 8824 8810
subst 8828 8830 8767 8848 8849
* 1 8760
+ 8813 8851
* 5 8763
+ 8816 8853
= 8854 1
+ 8760 8851
+ 8763 8853
= 8857 8807
= 8853 1
+ 52 8572
+ 4865 8574
= 8861 1
+ 1 8572
+ 5 8574
= 8864 8
refl 8863
law 8866
subst 8865 8572 8295 8581 8867
+ 1 8574
= 8861 8869
refl 8860
law 8871
subst 8870 52 1 4927 8872
subst 8862 8863 8824 8868 8873
spec 4934 8490 4935
subst 8859 8860 8824 8874 8875
refl 8856
law 8877
subst 8858 8851 8824 8876 8878
+ 1 8853
= 8854 8880
= 8816 1
+ 7044 8613
+ 7044 8615
= 8884 1
+ 51 8613
+ 51 8615
= 8887 216
refl 8886
law 8889
subst 8888 8613 8490 8642 8890
= 8884 8646
refl 8883
law 8893
subst 8892 7044 51 7059 8894
subst 8885 8886 8760 8891 8895
spec 7066 8490 7067
subst 8882 8883 8760 8896 8897
refl 8852
law 8899
subst 8881 8813 8760 8898 8900
subst 8855 8856 8825 8879 8901
spec 5036 8760 8669
subst 8823 8852 8825 8902 8903
subst 8823 8825 8767 8850 8904
refl 8820
law 8906
subst 8822 8814 8767 8905 8907
+ 1 8817
= 8818 8909
refl 8815
law 8911
subst 8910 8813 8760 8898 8912
subst 8819 8820 8768 8908 8913
* 8762 1
+ 55 5034
= 8915 8916
spec 5037 216 5038
spec 8917 8760 8918
subst 8765 8815 8768 8914 8919
subst 8765 8768 8302 8812 8920
* 193 1
s 8922
* 8759 8923
* 8762 8292
= 8925 8915
= 8292 1
+ 8490 51
+ 8494 51
= 8929 1
+ 51 8286
+ 1 8931
spec 6368 8286 6370
+ 8286 51
+ 1 8934
+ 339 51
+ 5 8936
= 8937 8
= 8357 8694
spec 15 8286 809
spec 8939 51 8940
refl 8935
law 8942
subst 8938 8934 8931 8941 8943
spec 8530 51 8531
subst 8930 8935 8932 8944 8945
subst 8930 8932 8760 8933 8946
s 8490
= 1 8929
+ 8490 0
s 8950
+ 8494 0
s 8952
= 8953 193
add0 8490
law 8955
refl 8951
law 8957
subst 8954 8950 8490 8956 8958
addS 8490 0
law 8960
subst 8930 8951 8948 8959 8961
refl 8928
law 8963
subst 8949 8928 8948 8962 8964
= 8292 193
= 8291 1
* 216 1
* 5033 5
= 8969 1
+ 55 8286
+ 760 339
= 8972 8694
refl 8971
law 8974
subst 8973 55 1 5437 8975
spec 5036 1 8669
subst 8970 8971 8490 8976 8977
= 8291 64
refl 8922
law 8980
subst 8979 193 216 7535 8981
subst 8967 8968 8490 8978 8982
refl 8923
law 8984
subst 8966 8922 8490 8983 8985
subst 8927 8948 8928 8965 8986
subst 8927 8928 8760 8947 8987
refl 8924
law 8989
subst 8926 8923 8760 8988 8990
* 1 8292
= 8293 8992
s 193
= 1556 1
+ 216 51
+ 5033 51
= 8997 1
+ 51 7516
+ 51 7484
= 9000 216
refl 8999
law 9002
subst 9001 7516 216 7518 9003
spec 6918 51 7512
subst 8998 8999 8759 9004 9005
s 216
= 1 8997
+ 216 0
s 9009
+ 5033 0
s 9011
= 9012 193
add0 216
law 9014
refl 9010
law 9016
subst 9013 9009 216 9015 9017
addS 216 0
law 9019
subst 8998 9010 9007 9018 9020
refl 8996
law 9022
subst 9008 8996 9007 9021 9023
= 1556 193
refl 8994
law 9026
subst 9025 193 216 7535 9027
subst 8995 9007 8996 9024 9028
subst 8995 8996 8759 9006 9029
* 8994 8923
refl 9031
law 9032
subst 8993 8994 8759 9030 9033
subst 8294 8924 8761 8991 9034
subst 8294 8761 8302 8921 9035
subst 8294 8302 8305 8758 9036
subst 8289 193 5 8290 9037
mp 8282 8283 9038
intro 9039
mp 8279 809 9040
intro 9041
gen 9042
mp 196 8272 9043
intro 9044
dne 9045
intro 9046
gen 9047
mp 347 8270 9048
intro 9049
spec 198 1 809
= 0 1
imp 9052 89
imp 229 9053
spec 189 0 809
spec 9054 1 9055
mp 229 9056 809
subst 3619 1 0 809 3742
mp 9052 9057 9058
intro 9059
mp 192 9051 9060
intro 9061
gen 9062
mp 338 9050 9063
intro 9064
imp 316 89
all 9066
= 3404 17
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
imp 616 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
* 193 5
spec 300 9078 809
spec 9077 17 9079
imp 624 89
all 9081
imp 9082 89
spec 9081 1 809
imp 3411 624
* 381 1
+ 9086 5
= 9087 512
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
imp 924 9092
imp 9093 89
imp 9094 933
all 9095
= 309 519
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
imp 307 9101
imp 9102 89
= 519 318
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 307 9108
imp 9109 89
imp 9103 9110
all 9111
all 9112
spec 329 112 809
spec 9113 17 9114
spec 9096 5 9115
spec 9085 1 9116
mp 316 9117 809
mp 325 9084 9118
intro 9119
mp 9083 809 9120
intro 9121
gen 9122
mp 9067 9080 9123
intro 9124
dne 9125
gen 9126
gen 9127
gen 9128
mp 336 9065 9129
intro 9130
mp 315 809 3550
intro 9132
dne 9133
mp 307 809 9134
mp 313 809 809
intro 9136
intro 9137
mp 315 809 9138
intro 9139
dne 9140
spec 464 1 809
= 364 1
= 1 3563
subst 9144 309 127 809 3574
subst 9143 309 318 3575 9145
mp 319 9142 9146
intro 9147
mp 466 809 9148
intro 9149
gen 9150
mp 312 9141 9151
intro 9152
dne 9153
mp 322 9135 9154
intro 9155
intro 9156
gen 9157
gen 9158
gen 9159
gen 9160
mp 330 9131 9161
intro 9162
= 289 168
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 287 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 299 9173
all 9174
= 7 168
imp 9176 89
all 9177
imp 9178 89
+ 8273 5
= 9180 0
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9179 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
ind 299
+ 58 0
= 9192 0
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 220 9197
imp 9198 89
spec 9188 0 809
mp 220 809 7449
* 193 0
+ 9202 0
= 9203 0
spec 9194 0 809
* 6 0
+ 9206 0
= 9207 1
mul0 193
law 9209
add0 9202
law 9211
subst 9208 9202 0 9210 9212
mp 9204 9205 9213
intro 9214
mp 9196 9201 9215
intro 9216
mp 9199 9200 9217
intro 9218
mp 9190 9191 9219
+ 571 5
= 9221 283
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 6537 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
mp 293 809 809
intro 9232
intro 9233
mp 295 809 9234
intro 9235
dne 9236
+ 3615 5
= 9238 561
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 6628 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
= 6 283
imp 9249 89
= 1235 561
imp 9251 89
all 9252
imp 9253 89
+ 571 168
= 9255 283
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 9254 9260
imp 9261 89
spec 9246 6 809
imp 7483 89
= 1241 5
imp 9265 89
all 9266
imp 9267 89
imp 9264 9268
imp 1287 9269
spec 210 6 809
spec 9270 283 9271
mp 2704 9272 809
mp 9250 9273 809
mp 9254 809 9274
+ 288 6
= 9276 168
spec 9257 1 809
+ 568 168
= 9279 1
s 289
s 3597
= 9282 193
refl 9281
law 9284
subst 9283 289 17 809 9285
addS 288 5
law 9287
subst 9280 9281 168 9286 9288
mp 9277 9278 9289
intro 9290
mp 9259 9275 9291
intro 9292
mp 9262 9263 9293
intro 9294
mp 9248 809 9295
intro 9296
+ 571 0
= 9298 283
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 4379 9303
imp 9304 89
spec 9246 0 809
spec 220 112 809
mp 4379 809 9307
* 283 193
+ 9309 0
= 9310 168
spec 9300 193 809
+ 4047 0
= 9313 1
+ 288 283
= 3888 1
+ 64 1
+ 64 168
= 9317 9318
= 1 561
= 1 168
refl 6
law 9322
subst 9321 6 283 809 9323
refl 283
law 9325
subst 9320 283 6 9324 9326
+ 58 6
refl 9328
law 9329
subst 9319 6 283 9327 9330
subst 9316 9276 168 9289 9331
mulS 283 1
law 9333
add0 9309
law 9335
subst 9314 9309 9315 9334 9336
subst 9314 9315 168 9332 9337
mp 9311 9312 9338
intro 9339
mp 9302 9308 9340
intro 9341
mp 9305 9306 9342
intro 9343
mp 9248 809 9344
intro 9345
mp 9250 9297 9346
intro 9347
dne 9348
mp 9248 809 9349
intro 9350
gen 9351
mp 292 9237 9352
intro 9353
dne 9354
intro 9355
mp 295 809 3777
intro 9357
dne 9358
mp 287 9356 9359
mp 9231 809 9360
intro 9361
gen 9362
mp 298 809 9363
intro 9364
dne 9365
intro 9366
gen 9367
mp 9175 9220 9368
gen 9369
mp 301 9163 9370
intro 9371
= 8 283
imp 9373 89
all 9374
imp 9375 89
imp 9376 268
imp 229 9377
all 9378
imp 9379 272
imp 9380 89
imp 9381 89
imp 229 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 280 9387
all 9388
= 8 0
imp 9390 89
all 9391
imp 9392 89
imp 9393 268
imp 229 9394
all 9395
imp 9396 200
imp 9397 89
imp 9398 89
imp 229 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
ind 280
= 59 168
imp 9406 89
all 9407
imp 9408 89
imp 9393 9409
imp 229 9410
all 9411
imp 102 89
imp 9412 9413
imp 9414 89
imp 9415 89
imp 220 9416
imp 9417 89
spec 9402 193 809
= 216 0
imp 9420 89
all 9421
imp 9422 89
spec 181 0 809
imp 108 229
imp 225 9425
all 9426
spec 125 51 809
spec 9427 1 9428
spec 9426 0 9429
mp 229 9430 809
mp 9393 9431 809
mp 9423 9424 9432
intro 9433
dne 9434
intro 9435
intro 9436
gen 9437
mp 9412 809 9438
mp 102 9439 3386
intro 9440
mp 9415 9201 9441
intro 9442
mp 9418 9419 9443
intro 9444
mp 9404 9405 9445
= 8 561
imp 9447 89
all 9448
imp 9449 89
imp 9450 268
imp 229 9451
all 9452
imp 635 89
imp 9453 9454
imp 9455 89
imp 9456 89
imp 229 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
* 5 168
= 216 9463
imp 9464 89
all 9465
imp 9466 89
* 17 283
= 59 9468
imp 9469 89
all 9470
imp 9471 89
imp 9376 9472
imp 229 9473
all 9474
= 113 9463
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9475 9480
imp 9481 89
imp 9482 89
imp 9467 9483
imp 9484 89
spec 9460 8736 809
= 216 168
imp 9487 89
all 9488
imp 9489 89
spec 236 1 809
spec 235 6 9491
mp 229 9492 809
spec 220 5 809
mp 9490 9493 9494
mp 9467 809 9495
imp 9321 89
= 70 112
imp 9498 89
all 9499
imp 9500 89
= 70 148
imp 9502 89
all 9503
imp 9504 89
imp 9501 9505
spec 249 1 809
spec 248 5 9507
spec 9506 168 9508
imp 363 416
imp 229 9510
spec 9511 1 809
mp 229 9512 809
spec 251 17 6751
spec 209 168 4153
mp 9376 9515 809
mp 9497 9516 809
mp 287 9514 9517
mp 264 9513 9518
mp 268 9509 9519
mp 9472 809 9520
intro 9521
= 64 9463
spec 9470 5 809
= 6872 9468
subst 3619 1 168 809 3742
* 1 283
= 288 9527
spec 66 168 809
spec 9528 5 9529
subst 9525 168 1 9526 9530
mp 9523 9524 9531
intro 9532
mp 9472 809 9533
intro 9534
mp 9497 9522 9535
intro 9536
dne 9537
intro 9538
intro 9539
gen 9540
mp 9475 809 9541
= 8 9463
imp 9543 89
all 9544
imp 9545 89
spec 2478 1 2479
spec 4320 8736 9547
mp 121 9548 809
spec 259 1 809
spec 258 6 9550
mp 9490 9551 9494
mp 9546 9549 9552
mp 9479 9542 9553
intro 9554
mp 9482 9496 9555
intro 9556
mp 9485 9486 9557
intro 9558
intro 9559
mp 121 809 809
intro 9561
intro 9562
mp 273 809 9563
intro 9564
dne 9565
mp 121 9560 9566
intro 9567
mp 271 809 809
intro 9569
intro 9570
mp 273 809 9571
intro 9572
dne 9573
mp 271 9568 9574
intro 9575
mp 274 809 809
intro 9577
intro 9578
mp 276 809 9579
intro 9580
dne 9581
mp 274 9576 9582
intro 9583
mp 276 809 2661
intro 9585
dne 9586
mp 229 9584 9587
intro 9588
mp 277 9589 809
mp 9462 809 9590
intro 9591
gen 9592
mp 279 809 9593
intro 9594
dne 9595
intro 9596
gen 9597
mp 9389 9446 9598
gen 9599
mp 282 9372 9600
intro 9601
+ 4868 1
= 9603 69
imp 9604 89
all 9605
imp 9606 89
= 25 4868
imp 9608 89
all 9609
imp 9610 89
= 113 5720
imp 9612 89
all 9613
imp 9614 89
+ 5720 1
= 9616 5
imp 9617 89
all 9618
imp 9619 89
imp 9620 121
imp 9615 9621
spec 4321 4865 4322
spec 9622 59 9623
= 5 4865
spec 4160 4865 4161
= 1 4868
refl 4865
law 9628
subst 9627 4865 5 4891 9629
mp 9625 9626 9630
mp 9611 9624 9631
= 9616 148
imp 9633 89
all 9634
imp 9635 89
imp 229 9636
imp 6559 9637
= 147 5731
imp 9639 89
all 9640
imp 9641 89
imp 108 9642
imp 4371 9643
all 9644
= 2193 112
imp 9646 89
all 9647
imp 9648 89
* 364 17
+ 9650 1
= 9651 148
imp 9652 89
all 9653
imp 9654 89
imp 108 9655
imp 9649 9656
all 9657
all 9658
spec 157 5 809
spec 9659 5 9660
spec 9645 51 9661
spec 9638 1 9662
mp 2696 9663 2698
mp 229 9664 809
mp 9607 9632 9665
intro 9666
gen 9667
gen 9668
mp 260 9602 9669
intro 9670
+ 7486 1
= 9672 7484
imp 9673 89
all 9674
imp 9675 89
= 5598 18
imp 9677 89
all 9678
imp 9679 89
imp 9680 4318
all 9681
spec 166 5 809
spec 9682 1 9683
spec 164 51 9684
= 169 7484
imp 9686 89
all 9687
imp 9688 89
= 9672 168
imp 9690 89
all 9691
imp 9692 89
+ 5883 1
= 9694 283
imp 9695 89
all 9696
imp 9697 89
= 9694 5
imp 9699 89
all 9700
imp 9701 89
imp 1287 9702
imp 9698 9703
+ 5046 1
= 9705 17
imp 9706 89
all 9707
imp 9708 89
= 9705 5
imp 9710 89
all 9711
imp 9712 89
imp 108 9713
imp 9709 9714
all 9715
spec 125 7484 809
spec 9716 6 9717
spec 9704 7516 9718
= 7484 6
imp 7488 9702
spec 110 7484 809
spec 9721 6 9722
subst 9321 6 5033 7505 9323
subst 7488 5033 6 9724 7485
mp 9720 9723 9725
mp 9693 9719 9726
= 7 7484
imp 9728 89
all 9729
imp 9730 89
= 665 168
imp 9732 89
all 9733
imp 9734 89
imp 186 1287
imp 9735 9736
spec 2763 193 2764
spec 9737 7516 9738
mp 173 9739 809
= 193 7516
imp 7515 186
spec 110 193 809
spec 9742 7516 9743
subst 7519 7516 216 7518 7533
subst 7515 216 7516 9745 7535
mp 9741 9744 9746
mp 9731 9740 9747
mp 9689 9727 9748
mp 9676 9685 9749
intro 9750
gen 9751
gen 9752
mp 253 9671 9753
intro 9754
= 5378 348
imp 9756 89
all 9757
imp 9758 89
* 112 64
= 9760 69
spec 9757 64 809
* 127 5531
= 9763 1
* 238 5
* 5731 17
= 9766 6872
refl 9765
law 9768
subst 9767 238 17 809 9769
= 1 9766
spec 6240 1 6241
spec 5766 5 9772
subst 9771 9765 9760 9773 9769
subst 9764 9765 69 9770 9774
mp 9761 9762 9775
intro 9776
mp 9759 809 9777
intro 9778
gen 9779
mp 241 809 9780
intro 9781
dne 9782
intro 9783
gen 9784
gen 9785
gen 9786
mp 250 9755 9787
intro 9788
+ 7044 1
= 9790 69
imp 9791 89
all 9792
imp 9793 89
= 216 7044
imp 9795 89
all 9796
imp 9797 89
= 9790 5
imp 9799 89
all 9800
imp 9801 89
imp 9802 229
imp 9798 9803
spec 9427 7044 9428
spec 9804 59 9805
= 51 7044
= 51 1
imp 9808 229
spec 110 51 809
spec 9809 7044 9810
= 1 7044
refl 7044
law 9813
subst 9812 7044 51 7059 9814
mp 9807 9811 9815
mp 9798 9806 9816
= 9790 148
imp 9818 89
all 9819
imp 9820 89
imp 229 9821
imp 493 9822
= 4390 5731
imp 9824 89
all 9825
imp 9826 89
imp 108 9827
imp 359 9828
all 9829
spec 4405 5 4406
spec 9830 51 9831
spec 9823 1 9832
mp 225 9833 809
mp 229 9834 809
mp 9794 9817 9835
intro 9836
intro 9837
gen 9838
gen 9839
mp 237 9789 9840
intro 9841
imp 97 220
spec 175 0 809
spec 9843 1 9844
mp 97 9845 6519
gen 9846
mp 221 9842 9847
intro 9848
spec 2763 1 2764
spec 6513 5 9850
spec 1537 1 1538
mp 108 9852 809
mp 187 9853 809
mp 186 9851 9854
mp 204 9855 809
mp 2745 2746 9856
intro 9857
dne 9858
intro 9859
intro 9860
gen 9861
gen 9862
mp 215 9849 9863
intro 9864
mp 192 9051 809
= 562 112
imp 9867 89
all 9868
imp 9869 89
spec 9868 1 809
+ 561 5
= 9872 1
= 1 133
refl 135
law 9875
subst 9874 135 17 809 9876
subst 4682 17 135 9877 4689
= 9872 128
+ 51 2485
+ 112 193
+ 127 6
= 1 9882
= 9882 1
+ 112 216
+ 127 5033
= 9886 1
+ 51 113
+ 51 2283
= 9889 216
spec 5271 1 5272
refl 9888
law 9892
subst 9890 113 2485 9891 9893
+ 127 216
+ 51 128
= 9895 9896
spec 5283 51 5284
spec 9897 1 9898
subst 9887 9888 9880 9894 9899
= 9882 128
refl 9881
law 9902
subst 9901 193 216 7535 9903
subst 9884 9885 9880 9900 9904
subst 9883 9881 9880 9905 9903
+ 5675 1
+ 5014 5
= 9908 1
+ 5014 1
= 9910 9896
spec 6919 112 6920
spec 9911 1 9912
subst 9909 9888 9880 9894 9913
= 9872 13
refl 665
law 9916
subst 9915 283 5675 5901 9917
subst 9873 9907 9880 9914 9918
subst 9873 9880 9881 9906 9919
subst 9879 193 5 8290 9920
subst 9873 135 17 9878 9921
mp 6508 9871 9922
intro 9923
mp 9870 809 9924
intro 9925
gen 9926
mp 196 9866 9927
intro 9928
dne 9929
mp 6511 809 9930
intro 9931
= 112 1
= 112 113
= 1 5887
refl 7491
law 9936
subst 9935 7491 17 7907 9937
subst 9934 0 1 9058 9938
subst 9933 25 5 809 9939
mp 37 809 9940
intro 9941
dne 9942
mp 6511 809 9943
intro 9944
mp 192 9932 9945
intro 9946
dne 9947
mp 6511 809 9948
intro 9949
gen 9950
mp 107 809 9951
intro 9952
dne 9953
intro 9954
intro 9955
gen 9956
gen 9957
mp 211 9865 9958
intro 9959
imp 186 89
= 8 168
imp 9962 89
all 9963
imp 9964 89
imp 9961 9965
all 9966
imp 206 9967
all 9968
imp 97 89
imp 9970 9393
all 9971
ind 206
mp 97 809 6519
intro 9974
dne 9975
intro 9976
gen 9977
mp 9972 9973 9978
= 25 283
imp 9980 89
all 9981
imp 9982 89
spec 175 1 809
spec 174 17 9984
imp 9454 363
spec 9986 1 809
= 562 6
imp 9988 89
all 9989
imp 9990 89
imp 635 9991
spec 175 17 809
spec 9992 1 9993
mp 121 9994 809
subst 2760 193 5 8290 9995
mp 6511 809 9996
intro 9997
mp 272 9987 9998
mp 264 9985 9999
subst 9450 193 5 8290 10000
mp 9983 809 10001
intro 10002
gen 10003
mp 196 9866 10004
intro 10005
dne 10006
mp 9965 809 10007
intro 10008
spec 97 6 809
subst 9376 0 1 9058 10010
mp 9965 809 10011
intro 10012
mp 192 10009 10013
intro 10014
dne 10015
intro 10016
gen 10017
intro 10018
gen 10019
mp 9969 9979 10020
mp 207 9960 10021
intro 10022
= 193 0
imp 10024 89
= 6 193
imp 10026 89
all 10027
imp 10028 89
imp 10025 10029
imp 198 10030
all 10031
= 0 0
imp 10033 89
= 0 193
imp 10035 89
all 10036
imp 10037 89
imp 10034 10038
ind 198
refl 0
law 10041
mp 10033 809 10042
intro 10043
dne 10044
intro 10045
mp 10039 10040 10046
= 193 193
spec 10027 1 809
refl 193
law 10050
mp 10048 10049 10051
intro 10052
intro 10053
intro 10054
gen 10055
mp 10032 10047 10056
mp 199 10023 10057
intro 10058
mp 186 9851 809
spec 110 1 809
spec 109 5 10061
subst 1572 5 1 809 1574
mp 3619 10062 10063
mp 204 10060 10064
mp 2745 2746 10065
intro 10066
intro 10067
gen 10068
gen 10069
mp 190 10059 10070
intro 10071
nz 1
law 10073
+ 5 193
= 10075 7489
+ 1 6
= 10077 7521
= 6 0
imp 10078 10079
+ 1 168
= 10081 13
= 168 5
imp 10082 10083
all 10084
spec 46 193 809
spec 10085 0 10086
spec 10080 5 10087
+ 17 6
= 10089 1
= 1 7491
refl 7489
law 10092
subst 10091 7489 5 7495 10093
subst 7467 5 7489 10094 809
+ 17 5033
= 10096 1
+ 17 216
= 10098 7477
spec 5124 51 5125
spec 10099 1 10100
subst 10097 6367 7464 7475 10101
= 10089 25
refl 10075
law 10104
subst 10103 193 216 7535 10105
subst 10090 6366 7464 10102 10106
subst 10090 7464 7 7510 10107
subst 10090 7 7489 10095 10108
mp 10076 10088 10109
mp 10024 10074 10110
mp 89 809 10111
intro 10112
gen 10113
mp 179 809 10114
intro 10115
dne 10116
intro 10117
gen 10118
mp 182 10072 10119
intro 10120
spec 9733 1 809
+ 283 5
= 10123 193
= 1 135
refl 25
law 10126
subst 10125 25 5 809 10127
subst 1572 5 25 10128 1574
= 10123 1
+ 51 42
s 25
s 135
= 1 10133
= 10133 1
+ 42 51
+ 5 112
+ 10137 51
= 10138 1
+ 1 7468
spec 6368 17 6370
+ 1 7486
+ 5 5883
= 10143 8
refl 10142
law 10145
subst 10144 7486 7468 7902 10146
+ 10137 1
= 10148 5122
spec 22 17 4814
spec 10149 51 10150
subst 10139 10142 10140 10147 10151
subst 10139 10140 10131 10141 10152
s 42
= 1 10138
+ 42 0
s 10156
+ 10137 0
s 10158
= 10159 193
add0 42
law 10161
refl 10157
law 10163
subst 10160 10156 42 10162 10164
addS 42 0
law 10166
subst 10139 10157 10154 10165 10167
refl 10136
law 10169
subst 10155 10136 10154 10168 10170
= 10133 193
spec 2486 1 2487
refl 10132
law 10174
subst 10172 25 42 10173 10175
subst 10135 10154 10136 10171 10176
subst 10135 10136 10131 10153 10177
subst 10134 10132 10131 10178 10175
+ 5675 5
= 10180 1
+ 51 135
= 10182 216
refl 7477
law 10184
subst 10183 25 42 10173 10185
= 9907 9888
spec 6919 17 6920
spec 10187 1 10188
subst 10181 7477 10131 10186 10189
= 10123 13
refl 169
law 10192
subst 10191 168 7468 7917 10193
subst 10130 7476 10131 10190 10194
subst 10130 10131 10132 10179 10195
subst 10124 25 5 10129 10196
mp 170 10122 10197
intro 10198
mp 9735 809 10199
intro 10200
gen 10201
mp 107 809 10202
intro 10203
dne 10204
intro 10205
gen 10206
gen 10207
mp 176 10121 10208
intro 10209
spec 130 1 809
+ 113 5
= 10212 18
= 5598 113
= 2283 112
imp 10214 10215
= 2125 8
= 2124 5
imp 10217 10218
all 10219
spec 40 113 809
spec 10220 17 10221
spec 10216 5 10222
+ 2283 17
= 10224 1
+ 1 10137
+ 133 5
= 1 10227
= 10227 1
+ 17 127
+ 10230 5
= 10231 1
+ 5 2485
spec 32 112 5140
+ 17 2283
= 10235 25
refl 5122
law 10237
subst 10236 113 2485 9891 10238
+ 10230 1
+ 17 128
= 10240 10241
spec 4771 112 4772
spec 10242 1 10243
subst 10232 5122 10233 10239 10244
subst 10232 10233 10226 10234 10245
= 10227 13
spec 5271 5 5272
refl 159
law 10249
subst 10247 135 10137 10248 10250
subst 10229 10148 10226 10246 10251
subst 10228 159 10226 10252 10250
+ 2485 5
+ 5 127
+ 10255 17
= 10256 1
+ 1 135
+ 5 133
= 10259 8
refl 10258
law 10261
subst 10260 135 10137 10248 10262
+ 10255 1
= 10264 5292
spec 22 112 4814
spec 10265 5 10266
subst 10257 10258 10226 10263 10267
= 10224 42
refl 10212
law 10270
subst 10269 113 2485 9891 10271
subst 10225 10254 10226 10268 10272
subst 10225 10226 159 10253 10273
subst 10225 159 18 809 10274
mp 10213 10223 10275
mp 114 10211 10276
intro 10277
mp 132 809 10278
intro 10279
gen 10280
mp 162 809 10281
intro 10282
dne 10283
intro 10284
gen 10285
gen 10286
gen 10287
mp 167 10210 10288
intro 10289
* 364 112
+ 10291 1
= 10292 146
imp 10293 89
all 10294
imp 10295 89
* 512 127
+ 10297 1
= 10298 10291
imp 10299 89
all 10300
imp 10301 89
+ 5507 5378
+ 10291 10303
= 10304 146
spec 10300 10303 809
+ 980 64
+ 10297 10307
= 10308 6024
= 1 4651
refl 475
law 10311
subst 10310 475 127 809 10312
subst 3565 127 475 10313 3567
* 4651 5
+ 980 10315
+ 10297 10316
* 4651 1
= 10317 10318
= 1 2283
refl 113
law 10321
subst 10320 113 17 809 10322
subst 4682 17 113 10323 4689
= 10317 1
+ 5507 5646
+ 4695 10326
+ 64 10327
* 475 113
* 4651 2283
= 1 10330
= 10330 1
+ 5 364
* 10333 2485
+ 17 512
* 10335 10255
= 10336 1
+ 64 5507
+ 4695 5646
+ 10338 10339
+ 5531 980
+ 4714 834
+ 10341 10342
= 10343 1
+ 5507 10339
+ 64 10345
+ 980 10342
+ 5531 10347
= 10348 5549
+ 980 4741
+ 4714 6904
= 10350 10351
spec 7961 4695 7962
spec 10352 5646 10353
refl 10346
law 10355
subst 10349 10345 10327 10354 10356
+ 10341 1
+ 5531 6904
= 10358 10359
spec 5666 5507 5667
spec 10360 10339 10361
subst 10344 10346 10328 10357 10362
* 5 2485
* 364 2485
+ 10364 10365
* 17 10255
* 512 10255
+ 10367 10368
= 10369 1
+ 10338 10365
+ 10341 10368
= 10372 10358
= 10368 1
+ 5030 10291
+ 5351 10297
= 10376 1
+ 4695 10291
+ 4714 10297
= 10379 4741
spec 5358 112 5359
refl 10378
law 10382
subst 10380 10291 5646 10381 10383
+ 1 10297
= 10376 10385
refl 10375
law 10387
subst 10386 5030 4695 5360 10388
subst 10377 10378 10339 10384 10389
* 512 8
+ 5351 5357
= 10391 10392
* 519 8
* 519 5
+ 10395 8105
= 10394 10396
all 10397
spec 74 364 809
spec 10398 1 10399
spec 10393 112 10400
subst 10374 10375 10339 10390 10401
refl 10371
law 10403
subst 10373 10365 10339 10402 10404
+ 1 10368
= 10369 10406
= 10367 1
+ 59 5507
+ 69 980
= 10410 7781
refl 10409
law 10412
subst 10411 59 64 6964 10413
spec 4882 1 4883
spec 72 112 10415
subst 10408 10409 10338 10414 10416
refl 10366
law 10418
subst 10407 10364 10338 10417 10419
subst 10370 10371 10340 10405 10420
* 10335 1
+ 70 5357
= 10422 10423
* 135 1
+ 238 59
= 10425 10426
all 10427
spec 80 5 809
spec 10428 364 10429
spec 10424 2485 10430
subst 10337 10366 10340 10421 10431
subst 10337 10340 10328 10363 10432
* 10333 113
* 10335 2283
= 10435 10422
refl 10434
law 10437
subst 10436 113 2485 9891 10438
* 1 2283
= 10330 10440
spec 4976 5 4977
refl 10329
law 10443
subst 10441 475 10333 10442 10444
subst 10332 10434 10334 10439 10445
subst 10332 10334 10328 10433 10446
subst 10331 10329 10328 10447 10444
+ 4695 5507
+ 64 10449
+ 5646 10450
+ 4714 980
+ 5531 10452
+ 834 10453
= 10454 1
+ 5646 10449
+ 64 10456
+ 834 10452
+ 5531 10458
= 10459 5549
= 10458 1
+ 5646 5507
+ 4695 10462
+ 834 980
+ 4714 10464
= 10465 4741
+ 834 1
+ 1 834
= 10467 10468
spec 15 5646 809
spec 10469 5507 10470
refl 10463
law 10472
subst 10466 10462 10326 10471 10473
+ 834 4741
+ 4714 10467
= 10475 10476
+ 889 8
+ 889 1
+ 5 10479
= 10478 10480
all 10481
spec 34 5646 809
spec 10482 4695 10483
spec 10477 5507 10484
subst 10461 10463 10327 10474 10485
refl 10457
law 10487
subst 10460 10456 10327 10486 10488
+ 834 5549
+ 5531 10467
= 10490 10491
spec 10482 64 10483
spec 10492 10449 10493
subst 10455 10457 10328 10489 10494
* 475 1
+ 5507 10496
+ 5646 10497
+ 834 10316
= 10499 10467
= 10316 1
+ 64 4695
+ 5507 10502
+ 5531 4714
+ 980 10504
= 10505 1
+ 5507 4695
+ 64 10507
+ 980 4714
+ 5531 10509
= 10510 5549
spec 7782 4695 7783
refl 10508
law 10513
subst 10511 10507 10449 10512 10514
+ 980 5549
= 10516 10359
spec 7961 64 7962
spec 10517 4695 10518
subst 10506 10508 10450 10515 10519
= 10316 6904
= 10315 1
* 10333 1
* 10335 5
= 10524 1
+ 59 5030
+ 69 5351
= 10527 1
+ 64 5030
+ 5531 5351
= 10530 5549
refl 10529
law 10532
subst 10531 5030 4695 5360 10533
= 10527 5364
refl 10526
law 10536
subst 10535 59 64 6964 10537
subst 10528 10529 10502 10534 10538
spec 10424 1 10430
subst 10525 10526 10502 10539 10540
= 10315 64
refl 10496
law 10543
subst 10542 475 10333 10442 10544
subst 10522 10523 10502 10541 10545
refl 10497
law 10547
subst 10521 10496 10502 10546 10548
subst 10501 10503 10450 10520 10549
refl 10498
law 10551
subst 10500 10497 10450 10550 10552
+ 1 10316
= 10317 10554
+ 10291 10497
refl 10556
law 10557
subst 10555 10291 5646 10381 10558
subst 10325 10498 10451 10553 10559
subst 10325 10451 10328 10495 10560
subst 10325 10328 10329 10448 10561
subst 10319 113 17 10324 10562
subst 10309 475 127 10314 10563
mp 10305 10306 10564
intro 10565
mp 10302 809 10566
intro 10567
gen 10568
mp 116 809 10569
intro 10570
dne 10571
mp 10296 809 10572
intro 10573
gen 10574
mp 131 809 10575
intro 10576
dne 10577
intro 10578
intro 10579
gen 10580
gen 10581
gen 10582
gen 10583
mp 158 10290 10584
intro 10585
+ 364 112
+ 10587 1
= 10588 133
imp 10589 89
all 10590
imp 10591 89
+ 512 127
+ 10593 1
= 10594 10587
imp 10595 89
all 10596
imp 10597 89
+ 10587 8
= 10599 133
spec 10596 8 809
+ 10593 18
= 10602 2485
+ 4651 1
= 10602 10604
= 10602 1
+ 112 364
+ 5 10607
+ 1 10608
+ 475 113
+ 4651 2283
= 1 10611
= 10611 1
+ 10333 2485
+ 10335 10255
= 10615 1
+ 1 10607
+ 5 10617
spec 32 10607 5140
+ 364 2485
+ 5 10620
+ 512 10255
+ 17 10622
= 10623 25
= 10622 1
+ 1 10587
+ 5 10593
= 10627 8
spec 4976 112 4977
refl 10626
law 10630
subst 10628 10587 10607 10629 10631
+ 512 8
+ 5 2205
= 10633 10634
+ 519 8
+ 5 2220
= 10636 10637
all 10638
spec 34 364 809
spec 10639 1 10640
spec 10635 112 10641
subst 10625 10626 10617 10632 10642
refl 10621
law 10644
subst 10624 10620 10617 10643 10645
+ 10335 1
+ 17 2205
= 10647 10648
spec 4771 364 4772
spec 10649 2485 10650
subst 10616 10621 10618 10646 10651
subst 10616 10618 10609 10619 10652
+ 10333 113
+ 10335 2283
= 10655 10647
refl 10654
law 10657
subst 10656 113 2485 9891 10658
+ 1 2283
= 10611 10660
refl 10610
law 10662
subst 10661 475 10333 10442 10663
subst 10613 10654 10614 10659 10664
subst 10613 10614 10609 10653 10665
subst 10612 10610 10609 10666 10663
+ 10607 13
+ 127 512
+ 10669 4823
= 10670 1
+ 1 10333
+ 112 10672
+ 5 10335
+ 127 10674
= 10675 1
+ 112 10333
+ 1 10677
+ 127 10335
+ 5 10679
= 10680 8
+ 127 25
= 10682 10241
spec 5283 5 5284
spec 10683 364 10684
refl 10678
law 10686
subst 10681 10677 10608 10685 10687
spec 5293 10333 5294
subst 10676 10678 10609 10688 10689
+ 364 13
+ 112 10691
+ 512 4823
+ 127 10693
= 10694 128
= 10693 1
+ 1 475
+ 5 4651
= 10698 8
refl 10697
law 10700
subst 10699 475 10333 10442 10701
spec 10635 5 10641
subst 10696 10697 10672 10702 10703
refl 10692
law 10705
subst 10695 10691 10672 10704 10706
+ 10669 1
+ 127 2205
= 10708 10709
+ 475 1
= 10711 5280
all 10712
spec 23 112 809
spec 10713 364 10714
spec 10710 13 10715
subst 10671 10692 10673 10707 10716
subst 10671 10673 10609 10690 10717
+ 10607 8
+ 10669 18
= 10720 10708
refl 10719
law 10722
subst 10721 8 13 5082 10723
+ 1 18
= 10602 10725
refl 10599
law 10727
subst 10726 10587 10607 10629 10728
subst 10606 10719 10668 10724 10729
subst 10606 10668 10609 10718 10730
subst 10606 10609 10610 10667 10731
subst 10605 113 17 10324 10732
subst 10603 475 127 10314 10733
mp 10600 10601 10734
intro 10735
mp 10598 809 10736
intro 10737
gen 10738
mp 116 809 10739
intro 10740
dne 10741
mp 10592 809 10742
intro 10743
gen 10744
mp 131 809 10745
intro 10746
dne 10747
intro 10748
intro 10749
gen 10750
gen 10751
gen 10752
gen 10753
mp 145 10586 10754
intro 10755
= 5291 17
spec 9647 8 809
+ 364 18
= 10759 1
= 10759 13
= 1 2124
subst 10762 2283 112 809 2290
refl 112
law 10764
subst 6706 112 2283 10763 10765
+ 1 10255
+ 2124 5
= 1 10768
= 10768 1
+ 2482 5
= 10771 1
+ 5 3599
spec 32 127 5140
+ 17 475
= 10775 25
spec 5047 1 5048
refl 5292
law 10778
subst 10776 128 3599 10777 10779
+ 2482 1
+ 17 2193
= 10781 10782
spec 4771 127 4772
spec 10783 1 10784
subst 10772 5292 10773 10780 10785
subst 10772 10773 10767 10774 10786
= 10768 13
spec 5047 5 5048
refl 5598
law 10790
subst 10788 2283 10255 10789 10791
subst 10770 10264 10767 10787 10792
subst 10769 5598 10767 10793 10791
+ 127 13
+ 364 4823
= 10796 1
+ 5 2124
= 10798 8
refl 10660
law 10800
subst 10799 2283 10255 10789 10801
all 10635
spec 34 127 809
spec 10803 1 10804
spec 5282 5 10805
subst 10797 10660 10767 10802 10806
= 10759 2193
refl 5291
law 10809
subst 10808 8 13 5082 10810
subst 10760 10795 10767 10807 10811
subst 10760 10767 5598 10794 10812
subst 10761 2283 112 10766 10813
subst 10760 113 17 10324 10814
mp 10757 10758 10815
intro 10816
mp 9649 809 10817
intro 10818
gen 10819
mp 116 809 10820
intro 10821
dne 10822
mp 4318 809 10823
intro 10824
gen 10825
mp 116 809 10826
intro 10827
dne 10828
intro 10829
intro 10830
gen 10831
gen 10832
gen 10833
mp 126 10756 10834
intro 10835
= 7489 1
spec 106 0 809
= 7491 1
subst 10839 5 1 809 7495
mp 10837 10838 10840
intro 10841
intro 10842
gen 10843
gen 10844
mp 111 10836 10845
intro 10846
= 7516 193
spec 100 51 809
= 1 6
subst 10850 193 216 7535 10051
subst 7520 216 193 10851 7518
mp 10848 10849 10852
intro 10853
gen 10854
mp 103 10847 10855
intro 10856
spec 95 1 809
spec 3 1 809
mp 3 10858 10859
intro 10860
gen 10861
mp 98 10857 10862
intro 10863
= 7521 1
spec 90 0 809
mp 10865 10866 7525
intro 10867
gen 10868
mp 93 10864 10869
intro 10870
* 69 193
* 5 193
* 17 10873
= 10872 10874
imp 84 10875
all 10876
* 59 0
* 1 0
* 5 10879
= 10878 10880
ind 84
* 69 0
= 10883 1
* 5 0
* 17 0
= 10886 70
= 1 10885
mul0 1
law 10889
refl 10879
law 10891
subst 10888 10879 0 10890 10892
refl 10885
law 10894
subst 10887 0 10879 10893 10895
= 1 10886
mul0 5
law 10898
subst 10897 10885 0 10899 10895
subst 9052 10885 10880 10896 10900
mul0 59
law 10902
subst 10884 0 10880 10901 10903
mp 10881 10882 10904
* 348 6
= 10906 1
+ 82 69
* 348 5
+ 10909 348
= 10910 1
+ 83 69
+ 8212 348
= 10913 1
+ 59 5
* 17 10915
+ 69 17
* 112 10917
= 10918 238
* 17 6
= 1 10920
mulS 5 1
law 10922
refl 10873
law 10924
subst 10921 10873 10915 10923 10925
refl 10916
law 10927
subst 10919 10915 10873 10926 10928
= 1 10918
+ 69 1
* 112 10931
+ 8212 238
= 10932 10933
spec 5734 59 5735
spec 10934 5 10935
subst 10930 10916 10912 10936 10928
subst 10914 10916 10874 10929 10937
= 10910 7269
refl 10908
law 10940
subst 10939 82 83 809 10941
subst 10911 10912 10874 10938 10942
mulS 69 1
law 10944
subst 10907 10908 10874 10943 10945
intro 10946
gen 10947
mp 10877 10905 10948
gen 10949
gen 10950
mp 87 10871 10951
intro 10952
+ 112 17
* 10954 5
= 10955 1
* 1 18
* 5 10954
= 10958 1
+ 6872 64
+ 5507 5531
= 10961 1
+ 70 64
+ 148 5531
+ 148 1
= 10964 10965
spec 66 1 809
spec 65 5 10967
refl 10963
law 10969
subst 10966 64 59 10968 10970
+ 1 5531
= 10961 10972
spec 65 17 10967
refl 10960
law 10975
subst 10973 6872 70 10974 10976
subst 10962 10963 77 10971 10977
* 5 113
+ 5507 59
= 10979 10980
spec 73 17 4919
spec 10981 5 10982
subst 10959 10960 77 10978 10983
* 10954 1
* 1 10954
= 10985 10986
spec 66 18 809
spec 10987 1 10988
subst 10956 10957 77 10984 10989
gen 10990
gen 10991
gen 10992
mp 81 10953 10993
intro 10994
* 17 10075
* 17 193
+ 69 10997
= 10996 10998
imp 72 10999
all 11000
* 5 7521
+ 59 10885
= 11002 11003
ind 72
* 17 7489
= 11006 1
= 69 1
+ 59 0
+ 69 0
= 11010 10931
refl 11009
law 11012
subst 11011 0 10885 10900 11013
= 1 11010
add0 59
law 11016
subst 11015 11009 59 11017 11013
subst 11008 11009 11003 11014 11018
= 11006 70
refl 11002
law 11021
subst 11020 7521 1 7525 11022
subst 11007 59 11003 11019 11023
mp 11004 11005 11024
* 112 10089
= 11026 1
* 17 9
s 18
* 112 11029
= 11030 1
+ 68 17
* 112 18
+ 11033 112
= 11034 1
+ 71 17
+ 348 148
+ 11037 112
= 11038 1
+ 70 17
+ 69 11040
+ 148 112
+ 348 11042
+ 348 1
= 11043 11044
* 112 6
= 1 11046
mulS 17 1
law 11048
refl 10997
law 11050
subst 11047 10997 11040 11049 11051
refl 11041
law 11053
subst 11045 11040 10997 11052 11054
+ 11037 1
+ 348 10965
= 11056 11057
+ 5502 5
+ 11059 1
+ 5502 8
= 11060 11061
all 11062
spec 23 69 809
spec 11063 70 11064
spec 11058 17 11065
subst 11039 11041 10998 11055 11066
= 11034 2485
refl 11032
law 11069
subst 11068 68 71 809 11070
subst 11035 11036 10998 11067 11071
mulS 17 8
law 11073
subst 11031 11032 10998 11072 11074
= 11026 238
addS 5 1
law 11077
refl 10996
law 11079
subst 11076 10075 9 11078 11080
subst 11027 11028 10998 11075 11081
intro 11082
gen 11083
mp 11001 11025 11084
gen 11085
gen 11086
mp 75 10995 11087
intro 11088
= 10873 9078
imp 65 11090
all 11091
= 10879 48
ind 65
= 10885 1
* 0 5
= 1 11096
spec 49 1 809
refl 48
law 11099
subst 11097 48 0 11098 11100
subst 11095 0 48 11101 10890
mp 11093 11094 11102
= 10920 1
= 10917 1
+ 64 5
* 6 17
= 1 11107
spec 62 1 809
spec 61 5 11109
refl 9078
law 11111
subst 11108 9078 11106 11110 11112
= 10917 42
refl 10915
law 11115
subst 11114 59 64 809 11116
subst 11105 11106 9078 11113 11117
subst 11104 10915 9078 11118 10923
intro 11119
gen 11120
mp 11092 11103 11121
gen 11122
mp 67 11089 11123
intro 11124
* 6 193
+ 10873 193
= 11126 11127
imp 61 11128
all 11129
+ 10879 0
= 9202 11131
ind 61
= 9206 1
+ 10885 0
= 1 11135
add0 10879
law 11137
refl 11131
law 11139
subst 11136 11131 10879 11138 11140
subst 9052 10879 11131 11141 10893
subst 11134 0 11131 11142 9210
mp 11132 11133 11143
* 168 6
= 11145 1
+ 7746 168
= 11147 1
+ 60 6
+ 69 5
+ 11150 168
= 11151 1
+ 60 5
s 11153
+ 11150 17
s 11155
= 11156 1
+ 10915 1
s 11158
+ 10917 5
s 11160
= 11161 1
+ 10915 193
+ 10917 6
= 11164 10077
refl 11163
law 11166
subst 11165 10915 10873 10926 11167
= 1 11164
addS 10915 1
law 11170
subst 11169 11163 11159 11171 11167
subst 11162 11163 11127 11168 11172
= 11156 193
+ 11150 1
+ 10931 5
= 11175 11176
+ 445 1
+ 11044 5
= 11178 11179
all 11180
spec 29 59 809
spec 11181 1 11182
spec 11177 5 11183
refl 11154
law 11185
subst 11174 11153 11158 11184 11186
subst 11157 11159 11127 11173 11187
addS 60 5
law 11189
subst 11152 11154 11127 11188 11190
= 11147 10081
subst 11192 58 60 809 9330
subst 11148 11149 11127 11191 11193
mulS 6 1
law 11195
subst 11146 9328 11127 11194 11196
intro 11197
gen 11198
mp 11130 11144 11199
gen 11200
mp 63 11125 11201
intro 11202
* 51 193
= 11204 193
imp 56 11205
all 11206
* 51 0
= 11208 0
ind 56
mul0 51
law 11211
mp 11209 11210 11212
* 51 6
= 11214 1
+ 55 51
+ 760 51
= 11217 1
+ 55 0
s 11219
+ 760 0
s 11221
= 11222 1
s 55
= 761 193
refl 11224
law 11226
subst 11225 55 1 809 11227
= 11222 193
add0 55
law 11230
refl 11220
law 11232
subst 11229 11219 55 11231 11233
subst 11223 11224 193 11228 11234
addS 55 0
law 11236
subst 11218 11220 193 11235 11237
mulS 51 1
law 11239
subst 11215 11216 193 11238 11240
intro 11241
gen 11242
mp 11207 11213 11243
mp 57 11203 11244
intro 11245
= 4865 1
+ 10879 1
+ 10885 5
= 11249 1
= 11249 13
refl 11248
law 11252
subst 11251 10879 0 10890 11253
subst 11250 2 1 10859 11254
mulS 1 0
law 11256
subst 11247 11248 1 11255 11257
gen 11258
mp 54 11246 11259
intro 11260
* 0 193
= 11262 0
imp 49 11263
all 11264
* 0 0
= 11266 0
ind 49
mul0 0
law 11269
mp 11267 11268 11270
* 0 6
= 11272 1
+ 48 0
+ 11096 0
= 11275 1
add0 48
law 11277
subst 11276 48 0 809 11278
mulS 0 1
law 11280
subst 11273 11274 0 11279 11281
intro 11282
gen 11283
mp 11265 11271 11284
mp 50 11261 11285
intro 11286
= 113 25
imp 11288 3596
= 128 8
= 127 5
imp 11290 11291
all 11292
spec 40 17 809
spec 11293 5 11294
spec 11289 1 11295
= 135 1
= 10137 1
spec 14 5 7517
subst 11298 13 8 11299 809
subst 11297 42 8 11300 10173
mp 36 11296 11301
intro 11302
gen 11303
gen 11304
gen 11305
mp 47 11287 11306
intro 11307
+ 17 193
= 11309 10075
imp 11310 37
imp 38 11311
all 11312
= 7489 7521
imp 11314 104
ind 38
subst 10839 7521 1 7525 809
subst 1534 7489 1 11317 10094
intro 11318
mp 11315 11316 11319
= 10132 9
inj 25 8
law 11322
+ 112 6
= 11324 1
subst 11325 10075 9 11078 809
= 1 11324
addS 17 1
law 11328
refl 11309
law 11330
subst 11327 11309 10132 11329 11331
subst 10135 11309 9 11326 11332
mp 11321 11323 11333
mp 36 809 11334
intro 11335
intro 11336
gen 11337
mp 11313 11320 11338
gen 11339
gen 11340
mp 41 11308 11341
intro 11342
+ 112 18
= 11344 1
+ 10954 5
= 11346 1
+ 4823 1
+ 17 112
+ 11349 1
= 11350 5576
spec 4771 17 4772
spec 11351 1 11352
= 11346 13
spec 2486 5 2487
refl 19
law 11356
subst 11354 18 4823 11355 11357
subst 11347 11348 31 11353 11358
= 1 11346
+ 10954 1
= 11361 5575
spec 5600 5 5601
spec 11362 1 11363
subst 11360 19 20 11364 11357
subst 11345 19 31 11359 11365
gen 11366
gen 11367
gen 11368
mp 35 11343 11369
intro 11370
+ 17 13
+ 135 17
= 1 11373
spec 5600 1 5601
spec 4770 5 11375
refl 26
law 11377
subst 11374 26 11372 11376 11378
= 11344 113
refl 20
law 11381
subst 11380 8 13 5082 11382
subst 11345 11372 26 11379 11383
subst 11347 20 26 11384 11364
gen 11385
gen 11386
gen 11387
mp 30 11371 11388
intro 11389
+ 18 193
+ 17 10075
= 11391 11392
imp 21 11393
all 11394
+ 8 0
+ 5 7521
= 11396 11397
ind 21
+ 18 0
= 11400 1
= 18 25
= 1 7489
refl 7521
law 11404
subst 11403 7521 1 7525 11405
refl 8
law 11407
subst 11402 1 7521 11406 11408
add0 8
law 11410
subst 11401 8 11397 11409 11411
mp 11398 11399 11412
+ 10954 6
= 11414 1
s 19
s 11346
= 11417 1
s 20
s 11344
= 11420 1
+ 17 9
+ 112 11029
= 11423 113
= 1 10089
subst 11425 10075 9 11078 10105
refl 11422
law 11427
subst 11424 9 10075 11426 11428
= 1 11423
addS 17 8
law 11431
subst 11430 11422 11419 11432 11428
subst 11421 11422 11392 11429 11433
= 11417 193
refl 11416
law 11436
subst 11435 19 20 809 11437
subst 11418 11419 11392 11434 11438
addS 18 1
law 11440
subst 11415 11416 11392 11439 11441
intro 11442
gen 11443
mp 11395 11413 11444
gen 11445
gen 11446
mp 24 11390 11447
intro 11448
= 10075 7459
imp 14 11450
all 11451
= 7521 2
ind 14
+ 0 5
= 1 11455
refl 2
law 11457
subst 11456 2 1 10859 11458
subst 10837 1 2 11459 7525
mp 11453 11454 11460
= 11029 1
s 13
= 1 7462
spec 11 1 809
spec 10 5 11465
subst 11464 7459 11463 11466 7537
= 11029 193
refl 9
law 11469
subst 11468 8 13 809 11470
subst 11462 11463 7459 11467 11471
subst 10090 9 7459 11472 11078
intro 11473
gen 11474
mp 11452 11461 11475
gen 11476
mp 16 11449 11477
intro 11478
+ 6 193
s 10075
= 11480 11481
imp 10 11482
all 11483
+ 193 0
= 11485 7522
ind 10
+ 6 0
= 11488 1
subst 10026 1 7521 11406 10051
add0 193
law 11491
subst 11489 193 7522 11490 11492
mp 11486 11487 11493
+ 168 6
= 11495 1
s 7
s 7465
= 11498 1
s 9
s 11029
= 11501 193
refl 11500
law 11503
subst 11502 9 10075 11426 11504
= 11498 193
refl 11497
law 11507
subst 11506 7 9 809 11508
subst 11499 11500 11481 11505 11509
addS 6 1
law 11511
subst 11496 11497 11481 11510 11512
intro 11513
gen 11514
mp 11484 11494 11515
gen 11516
mp 12 11479 11517
intro 11518
+ 0 193
= 11520 193
imp 3 11521
all 11522
+ 0 0
= 11524 0
ind 3
add0 0
law 11527
mp 11525 11526 11528
+ 0 6
= 11530 1
s 2
s 11455
= 11533 193
refl 11532
law 11535
subst 11534 2 1 809 11536
addS 0 1
law 11538
subst 11531 11532 193 11537 11539
intro 11540
gen 11541
mp 11523 11529 11542
mp 4 11519 11543"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (n2 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + (n2 * n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (n2 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + (n2 * n0))))))))))))) :=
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
