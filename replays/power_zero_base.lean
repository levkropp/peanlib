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
s 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 5 0
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 33
+ 73 3
s 40
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 33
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
= 3 0
imp 103 104
all 105
all 106"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
s 0
+ 191 1
= 192 6
imp 193 76
all 194
imp 195 76
all 196
s 99
= 7 198
imp 199 76
all 200
imp 201 76
* 198 1
+ 203 5
= 204 17
imp 205 76
all 206
imp 207 76
imp 208 76
imp 202 209
imp 210 76
imp 211 76
all 212
imp 213 76
all 214
all 215
* 146 99
s 217
= 7 218
imp 219 76
all 220
imp 221 76
* 218 1
+ 223 5
= 224 114
imp 225 76
all 226
imp 227 76
imp 228 76
imp 222 229
imp 230 76
* 1 218
+ 232 5
= 114 233
imp 234 76
all 235
imp 236 76
imp 237 76
imp 222 238
imp 239 76
imp 231 240
all 241
all 242
all 243
all 244
imp 240 76
all 246
imp 247 76
all 248
all 249
all 250
= 7 17
imp 252 76
all 253
imp 254 76
imp 170 255
all 256
all 257
s 114
+ 259 1
v n5
s 261
= 260 262
imp 263 76
all 264
imp 265 76
* 259 5
+ 267 99
= 268 261
* 259 1
+ 270 17
= 271 261
imp 272 174
imp 269 273
imp 266 274
all 275
all 276
all 277
all 278
all 279
all 280
= 147 198
imp 282 76
all 283
imp 284 76
+ 203 17
= 286 114
imp 287 76
all 288
imp 289 76
imp 290 76
imp 285 291
imp 292 76
= 204 114
imp 294 76
all 295
imp 296 76
imp 297 76
imp 202 298
imp 299 76
imp 300 91
imp 293 301
all 302
all 303
all 304
all 305
imp 240 231
all 307
all 308
all 309
all 310
* 198 114
s 312
= 147 313
imp 314 76
all 315
imp 316 76
* 1 313
+ 318 17
= 261 319
imp 320 76
all 321
imp 322 76
imp 323 76
imp 317 324
imp 325 76
= 7 313
imp 327 76
all 328
imp 329 76
+ 318 5
= 261 331
imp 332 76
all 333
imp 334 76
imp 335 76
imp 330 336
imp 337 76
imp 338 91
imp 326 339
all 340
all 341
all 342
all 343
all 344
s 191
+ 346 1
* 191 5
s 348
= 347 349
imp 350 76
all 351
imp 352 76
* 1 349
+ 354 191
= 17 355
imp 356 76
all 357
imp 358 76
imp 359 76
imp 353 360
imp 361 76
v n6
s 363
= 147 364
imp 365 76
all 366
imp 367 76
v n7
* 5 369
s 370
+ 371 1
s 146
* 373 99
s 374
= 372 375
imp 376 76
all 377
imp 378 76
* 1 375
+ 380 370
= 114 381
imp 382 76
all 383
imp 384 76
imp 385 76
imp 379 386
imp 387 76
imp 240 388
imp 368 389
all 390
all 391
+ 198 1
s 259
* 394 5
s 395
= 393 396
imp 397 76
all 398
imp 399 76
* 1 396
+ 401 99
= 17 402
imp 403 76
all 404
imp 405 76
imp 406 76
imp 400 407
imp 408 76
imp 409 76
imp 392 410
imp 411 76
imp 412 76
imp 362 413
imp 414 76
imp 415 76
all 416
imp 417 76
imp 418 76
all 419
imp 420 76
= 147 369
imp 422 76
all 423
imp 424 76
v n8
* 5 426
s 427
+ 428 1
= 429 375
imp 430 76
all 431
imp 432 76
+ 380 427
= 114 434
imp 435 76
all 436
imp 437 76
imp 438 76
imp 433 439
imp 440 76
imp 240 441
imp 425 442
all 443
all 444
* 262 5
s 446
= 393 447
imp 448 76
all 449
imp 450 76
* 1 447
+ 452 99
= 17 453
imp 454 76
all 455
imp 456 76
imp 457 76
imp 451 458
imp 459 76
imp 460 76
imp 445 461
imp 462 76
imp 463 76
imp 362 464
imp 465 76
imp 466 76
all 467
imp 468 76
imp 469 76
all 470
imp 471 76
* 1 99
= 5 473
imp 474 76
imp 472 475
imp 476 76
imp 477 76
all 478
imp 479 76
imp 421 480
all 481
all 482
all 483
* 5 0
s 485
+ 486 1
= 487 375
imp 488 76
all 489
imp 490 76
+ 380 485
= 114 492
imp 493 76
all 494
imp 495 76
imp 496 76
imp 491 497
imp 498 76
imp 240 499
imp 425 500
all 501
all 502
imp 503 461
imp 504 76
imp 505 76
imp 362 506
imp 507 76
imp 508 76
all 509
imp 510 76
imp 511 76
all 512
imp 513 76
* 1 0
= 5 515
imp 516 76
imp 514 517
imp 518 76
imp 519 76
all 520
imp 368 500
all 522
all 523
imp 524 410
imp 525 76
imp 526 76
imp 362 527
imp 528 76
imp 529 76
all 530
imp 531 76
imp 532 76
all 533
imp 534 76
s 369
= 147 536
imp 537 76
all 538
imp 539 76
imp 540 500
all 541
all 542
s 262
* 544 5
s 545
= 393 546
imp 547 76
all 548
imp 549 76
* 1 546
+ 551 99
= 17 552
imp 553 76
all 554
imp 555 76
imp 556 76
imp 550 557
imp 558 76
imp 559 76
imp 543 560
imp 561 76
imp 562 76
imp 362 563
imp 564 76
imp 565 76
all 566
imp 567 76
imp 568 76
all 569
imp 570 76
= 147 426
imp 572 76
all 573
imp 574 76
imp 575 500
all 576
all 577
* 364 5
s 579
= 393 580
imp 581 76
all 582
imp 583 76
* 1 580
+ 585 99
= 17 586
imp 587 76
all 588
imp 589 76
imp 590 76
imp 584 591
imp 592 76
imp 593 76
imp 578 594
imp 595 76
imp 596 76
imp 362 597
imp 598 76
imp 599 76
all 600
imp 601 76
imp 602 76
all 603
imp 604 76
imp 605 517
imp 606 76
imp 607 76
all 608
imp 609 76
imp 571 610
imp 521 76
imp 535 612
all 613
hyp
spec 483 0 615
spec 614 5 616
spec 611 1 617
mp 535 618 615
= 5 0
= 17 1
mul0 1
law 622
subst 621 515 0 623 615
intro 624
mp 516 615 615
intro 626
intro 627
mp 518 615 628
intro 629
dne 630
mp 516 625 631
intro 632
mp 514 615 615
intro 634
intro 635
mp 518 615 636
intro 637
dne 638
mp 514 633 639
intro 640
mp 519 641 615
mp 620 615 642
intro 643
gen 644
mp 521 619 645
intro 646
dne 647
intro 648
gen 649
gen 650
intro 651
v n9
* 5 653
s 654
+ 655 1
= 656 375
imp 657 76
all 658
imp 659 76
+ 380 654
= 114 661
imp 662 76
all 663
imp 664 76
imp 665 76
imp 660 666
imp 667 76
imp 240 668
imp 575 669
all 670
all 671
imp 672 594
imp 673 76
imp 674 76
imp 362 675
imp 676 76
imp 677 76
all 678
imp 679 76
imp 680 76
all 681
imp 682 76
* 1 114
= 17 684
imp 685 76
imp 683 686
imp 687 76
imp 688 76
all 689
imp 690 76
= 147 653
imp 692 76
all 693
imp 694 76
v n10
* 5 696
s 697
+ 698 1
= 699 375
imp 700 76
all 701
imp 702 76
+ 380 697
= 114 704
imp 705 76
all 706
imp 707 76
imp 708 76
imp 703 709
imp 710 76
imp 240 711
imp 695 712
all 713
all 714
* 536 5
s 716
= 393 717
imp 718 76
all 719
imp 720 76
* 1 717
+ 722 99
= 17 723
imp 724 76
all 725
imp 726 76
imp 727 76
imp 721 728
imp 729 76
imp 730 76
imp 715 731
imp 732 76
imp 733 76
imp 362 734
imp 735 76
imp 736 76
all 737
imp 738 76
imp 739 76
all 740
imp 741 76
* 1 261
= 99 743
imp 744 76
imp 742 745
imp 746 76
imp 747 76
all 748
imp 749 76
* 262 17
s 751
= 7 752
imp 753 76
all 754
imp 755 76
* 1 752
+ 757 5
= 99 758
imp 759 76
all 760
imp 761 76
imp 762 76
imp 756 763
imp 764 76
imp 765 76
all 766
= 261 233
imp 768 76
all 769
imp 770 76
imp 771 76
imp 222 772
imp 773 76
imp 774 76
all 775
imp 776 76
all 777
spec 250 5 615
spec 778 1 779
spec 248 99 780
= 147 696
imp 782 76
all 783
imp 784 76
v n11
* 5 786
s 787
+ 788 1
= 789 375
imp 790 76
all 791
imp 792 76
+ 380 787
= 114 794
imp 795 76
all 796
imp 797 76
imp 798 76
imp 793 799
imp 800 76
imp 240 801
imp 785 802
all 803
all 804
s 426
* 806 5
s 807
= 393 808
imp 809 76
all 810
imp 811 76
* 1 808
+ 813 99
= 17 814
imp 815 76
all 816
imp 817 76
imp 818 76
imp 812 819
imp 820 76
imp 821 76
imp 805 822
imp 823 76
imp 824 76
imp 362 825
imp 826 76
imp 827 76
all 828
imp 829 76
imp 830 76
all 831
imp 832 76
* 1 363
= 114 834
imp 835 76
imp 833 836
imp 837 76
imp 838 76
all 839
imp 840 76
spec 839 1 615
= 114 355
imp 843 76
all 844
imp 845 76
imp 846 76
imp 353 847
imp 848 76
= 363 233
imp 850 76
all 851
imp 852 76
imp 853 76
imp 222 854
imp 855 76
= 363 661
imp 857 76
all 858
imp 859 76
imp 860 76
imp 660 861
imp 862 76
imp 856 863
imp 575 864
all 865
all 866
= 147 580
imp 868 76
all 869
imp 870 76
+ 585 17
= 114 872
imp 873 76
all 874
imp 875 76
imp 876 76
imp 871 877
imp 878 76
imp 879 76
imp 867 880
imp 881 76
imp 882 76
imp 849 883
imp 884 76
imp 885 76
all 886
imp 887 76
spec 740 17 615
* 191 17
s 890
= 347 891
imp 892 76
all 893
imp 894 76
* 1 891
+ 896 191
= 99 897
imp 898 76
all 899
imp 900 76
imp 901 76
imp 895 902
imp 903 76
* 146 114
s 905
= 7 906
imp 907 76
all 908
imp 909 76
* 1 906
+ 911 5
= 261 912
imp 913 76
all 914
imp 915 76
imp 916 76
imp 910 917
imp 918 76
* 373 114
s 920
= 429 921
imp 922 76
all 923
imp 924 76
* 1 921
+ 926 427
= 261 927
imp 928 76
all 929
imp 930 76
imp 931 76
imp 925 932
imp 933 76
imp 919 934
imp 425 935
all 936
all 937
imp 938 766
imp 939 76
imp 940 76
imp 904 941
imp 942 76
spec 886 5 615
mp 904 615 615
= 393 806
imp 946 76
all 947
imp 948 76
* 198 261
s 950
= 7 951
imp 952 76
all 953
imp 954 76
* 1 951
+ 956 5
= 363 957
imp 958 76
all 959
imp 960 76
imp 961 76
imp 955 962
imp 963 76
s 198
* 965 261
s 966
= 656 967
imp 968 76
all 969
imp 970 76
* 1 967
+ 972 654
= 363 973
imp 974 76
all 975
imp 976 76
imp 977 76
imp 971 978
imp 979 76
imp 964 980
imp 949 981
s 653
= 147 983
imp 984 76
all 985
imp 986 76
* 146 363
s 988
= 7 989
imp 990 76
all 991
imp 992 76
* 1 989
+ 994 5
= 369 995
imp 996 76
all 997
imp 998 76
imp 999 76
imp 993 1000
imp 1001 76
* 373 363
s 1003
= 699 1004
imp 1005 76
all 1006
imp 1007 76
* 1 1004
+ 1009 697
= 369 1010
imp 1011 76
all 1012
imp 1013 76
imp 1014 76
imp 1008 1015
imp 1016 76
imp 1002 1017
imp 987 1018
all 1019
spec 1020 5 615
spec 982 1 1021
+ 369 1
= 1023 536
imp 1024 76
all 1025
imp 1026 76
= 393 426
imp 1028 76
all 1029
imp 1030 76
+ 426 1
= 1032 5
imp 1033 76
all 1034
imp 1035 76
= 393 5
imp 1037 76
all 1038
imp 1039 76
imp 1036 1040
imp 1031 1041
= 260 17
imp 1043 76
all 1044
imp 1045 76
= 260 5
imp 1047 76
all 1048
imp 1049 76
imp 95 1050
imp 1046 1051
all 1052
spec 112 6 615
spec 1053 363 1054
spec 1042 364 1055
mp 425 1056 615
spec 89 363 615
mp 1027 1057 1058
mp 540 1022 1059
mp 919 1060 615
intro 1061
intro 1062
gen 1063
gen 1064
mp 938 615 1065
mp 765 1066 615
intro 1067
mp 940 945 1068
intro 1069
mp 943 944 1070
intro 1071
mp 888 889 1072
intro 1073
mp 742 615 1074
* 5 363
s 1076
+ 1077 1
* 544 17
s 1079
= 1078 1080
imp 1081 76
all 1082
imp 1083 76
* 1 1080
+ 1085 1076
= 99 1086
imp 1087 76
all 1088
imp 1089 76
imp 1090 76
imp 1084 1091
imp 1092 76
= 260 1080
imp 1094 76
all 1095
imp 1096 76
+ 1085 114
= 99 1098
imp 1099 76
all 1100
imp 1101 76
imp 1102 76
imp 1097 1103
imp 1104 76
+ 262 1
s 364
* 1107 99
s 1108
= 1106 1109
imp 1110 76
all 1111
imp 1112 76
* 1 1109
+ 1114 261
= 114 1115
imp 1116 76
all 1117
imp 1118 76
imp 1119 76
imp 1113 1120
imp 1121 76
= 7 1109
imp 1123 76
all 1124
imp 1125 76
+ 1114 5
= 114 1127
imp 1128 76
all 1129
imp 1130 76
imp 1131 76
imp 1126 1132
imp 1133 76
= 114 1
imp 1134 1135
imp 1122 1136
s 536
* 1138 114
s 1139
= 147 1140
imp 1141 76
all 1142
imp 1143 76
* 1 1140
+ 1145 17
= 261 1146
imp 1147 76
all 1148
imp 1149 76
imp 1150 76
imp 1144 1151
imp 1152 76
= 7 1140
imp 1154 76
all 1155
imp 1156 76
+ 1145 5
= 261 1158
imp 1159 76
all 1160
imp 1161 76
imp 1162 76
imp 1157 1163
imp 1164 76
imp 1165 91
imp 1153 1166
all 1167
= 147 951
imp 1169 76
all 1170
imp 1171 76
+ 956 17
= 363 1173
imp 1174 76
all 1175
imp 1176 76
imp 1177 76
imp 1172 1178
imp 1179 76
imp 964 91
imp 1180 1181
all 1182
all 1183
= 369 319
imp 1185 76
all 1186
imp 1187 76
imp 1188 76
imp 317 1189
imp 1190 76
= 369 331
imp 1192 76
all 1193
imp 1194 76
imp 1195 76
imp 330 1196
imp 1197 76
imp 1198 91
imp 1191 1199
all 1200
all 1201
all 1202
spec 344 17 615
spec 1203 5 1204
spec 1184 259 1205
spec 1168 99 1206
spec 1137 743 1207
mp 1105 1208 615
= 1106 262
imp 1210 76
all 1211
imp 1212 76
+ 364 1
= 1214 364
imp 1215 76
all 1216
imp 1217 76
* 364 99
s 1219
= 7 1220
imp 1221 76
all 1222
imp 1223 76
* 1 1220
+ 1225 5
= 114 1226
imp 1227 76
all 1228
imp 1229 76
imp 1230 76
imp 1224 1231
imp 1232 76
= 372 1109
imp 1234 76
all 1235
imp 1236 76
+ 1114 370
= 114 1238
imp 1239 76
all 1240
imp 1241 76
imp 1242 76
imp 1237 1243
imp 1244 76
imp 1233 1245
imp 1218 1246
imp 540 935
all 1248
spec 1249 114 615
spec 1247 1 1250
spec 79 259 615
mp 1213 1251 1252
mp 765 1253 615
mp 1093 1209 1254
mp 744 1075 1255
intro 1256
mp 747 842 1257
intro 1258
mp 841 615 1259
intro 1260
gen 1261
mp 767 781 1262
intro 1263
dne 1264
intro 1265
mp 409 615 615
intro 1267
intro 1268
mp 411 615 1269
intro 1270
dne 1271
mp 409 1266 1272
intro 1273
mp 392 615 615
intro 1275
intro 1276
mp 411 615 1277
intro 1278
dne 1279
mp 392 1274 1280
intro 1281
mp 412 615 615
intro 1283
intro 1284
mp 414 615 1285
intro 1286
dne 1287
mp 412 1282 1288
intro 1289
mp 362 615 615
intro 1291
intro 1292
mp 414 615 1293
intro 1294
dne 1295
mp 362 1290 1296
intro 1297
mp 415 1298 615
mp 750 615 1299
intro 1300
gen 1301
mp 417 615 1302
intro 1303
dne 1304
mp 691 615 1305
intro 1306
gen 1307
mp 420 615 1308
intro 1309
dne 1310
intro 1311
gen 1312
gen 1313
gen 1314
mp 484 652 1315
intro 1316
* 313 1
+ 1318 5
= 1319 261
imp 1320 76
all 1321
imp 1322 76
imp 1323 76
imp 330 1324
imp 1325 76
+ 1318 17
= 1327 261
imp 1328 76
all 1329
imp 1330 76
imp 1331 76
imp 317 1332
imp 1333 76
* 259 261
s 1335
= 393 1336
imp 1337 76
all 1338
imp 1339 76
* 1336 1
+ 1341 99
= 1342 363
imp 1343 76
all 1344
imp 1345 76
imp 1346 76
imp 1340 1347
imp 1348 76
= 7 1336
imp 1350 76
all 1351
imp 1352 76
+ 1341 5
= 1354 363
imp 1355 76
all 1356
imp 1357 76
imp 1358 76
imp 1353 1359
imp 1360 76
imp 1361 621
imp 1349 1362
* 262 363
s 1364
= 147 1365
imp 1366 76
all 1367
imp 1368 76
* 1365 1
+ 1370 17
= 1371 369
imp 1372 76
all 1373
imp 1374 76
imp 1375 76
imp 1369 1376
imp 1377 76
= 7 1365
imp 1379 76
all 1380
imp 1381 76
+ 1370 5
= 1383 369
imp 1384 76
all 1385
imp 1386 76
imp 1387 76
imp 1382 1388
imp 1389 76
imp 1390 91
imp 1378 1391
all 1392
= 286 426
imp 1394 76
all 1395
imp 1396 76
imp 1397 76
imp 285 1398
imp 1399 76
= 204 426
imp 1401 76
all 1402
imp 1403 76
imp 1404 76
imp 202 1405
imp 1406 76
imp 1407 91
imp 1400 1408
all 1409
all 1410
spec 305 114 615
spec 1411 217 1412
spec 1393 5 1413
spec 1363 1 1414
* 1 1336
+ 1416 5
= 363 1417
imp 1418 76
all 1419
imp 1420 76
imp 1421 76
imp 1353 1422
imp 1423 76
imp 1424 1361
* 989 1
+ 1426 5
= 1427 369
imp 1428 76
all 1429
imp 1430 76
imp 1431 76
imp 993 1432
imp 1433 76
imp 1002 1434
all 1435
= 426 233
imp 1437 76
all 1438
imp 1439 76
imp 1440 76
imp 222 1441
imp 1442 76
= 224 426
imp 1444 76
all 1445
imp 1446 76
imp 1447 76
imp 222 1448
imp 1449 76
imp 1443 1450
all 1451
all 1452
spec 310 114 615
spec 1453 99 1454
spec 1436 17 1455
spec 1425 5 1456
mp 326 1457 615
mp 1334 1415 1458
spec 1425 1 1456
mp 338 1460 615
mp 1326 1459 1461
intro 1462
intro 1463
gen 1464
gen 1465
gen 1466
gen 1467
gen 1468
mp 345 1317 1469
intro 1470
mp 222 615 615
intro 1472
intro 1473
mp 239 615 1474
intro 1475
dne 1476
mp 222 615 1477
mp 237 615 615
intro 1479
intro 1480
mp 239 615 1481
intro 1482
dne 1483
spec 1329 1 615
* 313 5
+ 1486 17
= 1487 1
= 1 261
refl 114
law 1490
subst 1489 114 233 615 1491
= 1487 42
= 1318 318
spec 59 218 615
spec 1494 1 1495
refl 224
law 1497
subst 1493 223 232 1496 1498
subst 1488 233 114 1492 1499
mp 225 1485 1500
intro 1501
mp 1331 615 1502
intro 1503
gen 1504
mp 236 1484 1505
intro 1506
dne 1507
mp 228 1478 1508
intro 1509
intro 1510
gen 1511
gen 1512
gen 1513
gen 1514
mp 311 1471 1515
intro 1516
imp 272 76
all 1518
= 99 17
+ 267 17
= 268 1521
+ 1 114
+ 1 99
= 1523 1524
= 114 99
imp 1525 1526
+ 1 261
= 1528 13
= 261 5
imp 1529 1530
all 1531
spec 46 99 615
spec 1532 17 1533
spec 1527 267 1534
+ 751 114
= 1536 1
= 363 1
* 262 1
+ 1539 99
+ 751 99
= 1540 1541
= 1 5
= 1 17
= 8 99
imp 1545 76
all 1546
imp 1547 76
imp 1548 621
imp 108 1549
spec 189 5 615
spec 1550 1 1551
= 393 262
imp 1553 76
all 1554
imp 1555 76
= 260 364
imp 1557 76
all 1558
imp 1559 76
+ 446 99
= 1561 363
+ 1539 114
= 1563 363
imp 1564 174
imp 1562 1565
imp 1560 1566
= 1106 536
imp 1568 76
all 1569
imp 1570 76
+ 579 114
= 1572 369
* 364 1
+ 1574 261
= 1575 369
imp 1576 174
imp 1573 1577
imp 1571 1578
all 1579
= 1214 806
imp 1581 76
all 1582
imp 1583 76
+ 716 261
= 1585 426
* 536 1
+ 1587 17
= 1588 426
imp 1589 174
imp 1586 1590
imp 1584 1591
all 1592
all 1593
= 260 983
imp 1595 76
all 1596
imp 1597 76
+ 807 99
= 1599 653
* 806 1
+ 1601 17
= 1602 653
imp 1603 174
imp 1600 1604
imp 1598 1605
all 1606
all 1607
all 1608
= 268 696
= 271 696
imp 1611 174
imp 1610 1612
imp 266 1613
all 1614
all 1615
all 1616
all 1617
spec 280 261 615
spec 1618 114 1619
spec 1609 17 1620
spec 1594 99 1621
spec 1580 1 1622
spec 1567 5 1623
mp 1556 1624 615
mp 272 1625 615
mp 269 1626 615
mp 95 1552 1627
= 1106 364
imp 1629 76
all 1630
imp 1631 76
= 1536 363
= 1540 363
imp 1634 1548
imp 1633 1635
imp 1632 1636
= 1214 536
imp 1638 76
all 1639
imp 1640 76
+ 579 261
= 1642 369
+ 1574 114
= 1644 369
imp 1645 174
imp 1643 1646
imp 1641 1647
all 1648
+ 536 1
= 1650 806
imp 1651 76
all 1652
imp 1653 76
+ 716 363
= 1655 426
imp 1656 1590
imp 1654 1657
all 1658
all 1659
spec 1609 99 1620
spec 1660 17 1661
spec 1649 5 1662
spec 1637 1 1663
mp 266 1664 615
mp 269 1665 615
mp 272 1666 615
mp 174 1628 1667
refl 5
law 1669
subst 1544 5 1 1668 1670
refl 1
law 1672
subst 1543 1 5 1671 1673
refl 1521
law 1675
subst 1542 5 1 1674 1676
= 1 1561
refl 271
law 1679
subst 1678 271 261 615 1680
subst 1538 271 1521 1677 1681
subst 1537 261 1521 1682 615
mp 1522 1535 1683
mp 1520 615 1684
intro 1685
gen 1686
mp 1519 615 1687
intro 1688
dne 1689
mp 37 615 1690
intro 1691
gen 1692
mp 289 615 1693
intro 1694
dne 1695
intro 1696
mp 297 615 615
intro 1698
intro 1699
mp 299 615 1700
intro 1701
dne 1702
mp 297 1697 1703
intro 1704
mp 202 615 615
intro 1706
intro 1707
mp 299 615 1708
intro 1709
dne 1710
mp 202 1705 1711
intro 1712
mp 300 1713 615
intro 1714
mp 290 615 615
intro 1716
intro 1717
mp 292 615 1718
intro 1719
dne 1720
mp 290 1715 1721
intro 1722
mp 285 615 615
intro 1724
intro 1725
mp 292 615 1726
intro 1727
dne 1728
mp 285 1723 1729
intro 1730
mp 293 1731 615
intro 1732
intro 1733
gen 1734
gen 1735
gen 1736
gen 1737
mp 306 1517 1738
intro 1739
s 1536
+ 1741 1
= 1742 1536
imp 1743 76
all 1744
imp 1745 76
spec 159 268 615
+ 1561 1
= 1748 1536
imp 1749 76
all 1750
imp 1751 76
= 1742 1561
imp 1753 76
all 1754
imp 1755 76
+ 1219 261
s 1757
+ 1758 1
* 364 17
+ 1760 114
= 1759 1761
imp 1762 76
all 1763
imp 1764 76
+ 1761 1
= 1766 5
imp 1767 76
all 1768
imp 1769 76
= 1759 5
imp 1771 76
all 1772
imp 1773 76
imp 1770 1774
imp 1765 1775
* 536 114
+ 1777 363
s 1778
+ 1779 1
= 1780 17
imp 1781 76
all 1782
imp 1783 76
= 1780 5
imp 1785 76
all 1786
imp 1787 76
imp 95 1788
imp 1784 1789
all 1790
s 268
spec 112 1792 615
spec 1791 271 1793
spec 1776 268 1794
+ 751 262
+ 1796 1
= 1797 1561
imp 1798 76
all 1799
imp 1800 76
= 1742 1796
imp 1802 76
all 1803
imp 1804 76
+ 1219 364
= 1759 1806
imp 1807 76
all 1808
imp 1809 76
+ 1806 1
= 1811 5
imp 1812 76
all 1813
imp 1814 76
imp 1815 1774
imp 1810 1816
+ 267 259
spec 1791 1818 1793
spec 1817 271 1819
+ 751 259
+ 1821 1
= 1822 1796
imp 1823 76
all 1824
imp 1825 76
= 1742 1821
imp 1827 76
all 1828
imp 1829 76
+ 1219 262
= 1759 1831
imp 1832 76
all 1833
imp 1834 76
+ 1831 1
= 1836 5
imp 1837 76
all 1838
imp 1839 76
imp 1840 1774
imp 1835 1841
+ 267 198
spec 1791 1843 1793
spec 1842 1818 1844
= 1792 1843
= 1741 1
imp 1847 1774
spec 97 1792 615
spec 1848 1843 1849
= 1 1821
addS 267 99
law 1852
refl 1843
law 1854
subst 1851 1843 1792 1853 1855
mp 1846 1850 1856
mp 1830 1845 1857
+ 751 1
= 1859 751
imp 1860 76
all 1861
imp 1862 76
+ 1219 1
= 1864 1219
imp 1865 76
all 1866
imp 1867 76
= 1106 5
imp 1869 76
all 1870
imp 1871 76
+ 1219 5
= 1836 1873
imp 1874 76
all 1875
imp 1876 76
imp 1872 1877
imp 1868 1878
+ 1777 1
= 1880 1777
imp 1881 76
all 1882
imp 1883 76
+ 1777 17
+ 1885 1
+ 1777 5
= 1886 1887
imp 1888 76
all 1889
imp 1890 76
imp 95 1891
imp 1884 1892
all 1893
* 806 261
+ 1895 1
= 1896 99
imp 1897 76
all 1898
imp 1899 76
+ 1895 17
+ 1901 1
= 1902 122
imp 1903 76
all 1904
imp 1905 76
imp 95 1906
imp 1900 1907
all 1908
all 1909
spec 131 267 615
spec 1910 267 1911
spec 1894 198 1912
spec 1879 259 1913
spec 79 267 615
mp 1863 1914 1915
mp 266 1916 615
mp 1826 1858 1917
mp 1805 1820 1918
+ 446 1
= 1920 1561
imp 1921 76
all 1922
imp 1923 76
= 1797 446
imp 1925 76
all 1926
imp 1927 76
= 1811 1760
imp 1929 76
all 1930
imp 1931 76
+ 1760 1
= 1933 5
imp 1934 76
all 1935
imp 1936 76
imp 1937 1815
imp 1932 1938
+ 1777 536
+ 1940 1
= 1941 17
imp 1942 76
all 1943
imp 1944 76
= 1941 5
imp 1946 76
all 1947
imp 1948 76
imp 95 1949
imp 1945 1950
all 1951
spec 112 1818 615
spec 1952 270 1953
spec 1939 271 1954
* 262 146
+ 1956 1
= 1957 446
imp 1958 76
all 1959
imp 1960 76
= 1797 1956
imp 1962 76
all 1963
imp 1964 76
* 364 198
= 1811 1966
imp 1967 76
all 1968
imp 1969 76
+ 1966 1
= 1971 5
imp 1972 76
all 1973
imp 1974 76
imp 1975 1815
imp 1970 1976
* 259 6
spec 1952 1978 1953
spec 1977 270 1979
= 1818 1978
= 1796 1
imp 1982 1815
spec 97 1818 615
spec 1983 1978 1984
= 1 1956
mulS 259 5
law 1987
refl 1978
law 1989
subst 1986 1978 1818 1988 1990
mp 1981 1985 1991
mp 1965 1980 1992
= 1971 579
imp 1994 76
all 1995
imp 1996 76
imp 1040 1997
imp 1218 1998
= 1650 536
imp 2000 76
all 2001
imp 2002 76
* 536 17
+ 2004 1
= 2005 716
imp 2006 76
all 2007
imp 2008 76
imp 95 2009
imp 2003 2010
all 2011
+ 806 1
= 2013 99
imp 2014 76
all 2015
imp 2016 76
* 806 17
+ 2018 1
= 2019 135
imp 2020 76
all 2021
imp 2022 76
imp 95 2023
imp 2017 2024
all 2025
all 2026
spec 144 259 615
spec 2027 259 2028
spec 2012 6 2029
spec 1999 1 2030
mp 1213 2031 1252
mp 182 2032 615
mp 1961 1993 2033
mp 1928 1955 2034
= 271 271
spec 1922 17 615
mp 2036 2037 1680
intro 2038
mp 1924 2035 2039
mp 1801 1919 2040
mp 1756 1795 2041
= 271 268
= 1561 1
imp 2044 1770
spec 97 271 615
spec 2045 268 2046
= 1 1536
refl 268
law 2049
subst 2048 268 261 615 2050
subst 2044 261 268 2051 615
mp 2043 2047 2052
mp 1752 2042 2053
mp 1746 1747 2054
intro 2055
imp 174 76
spec 257 1 615
spec 256 5 2058
mp 2057 2059 615
mp 182 2056 2060
intro 2061
dne 2062
intro 2063
intro 2064
intro 2065
gen 2066
gen 2067
gen 2068
gen 2069
gen 2070
gen 2071
mp 281 1740 2072
intro 2073
imp 1543 76
spec 185 1 615
spec 184 5 2076
imp 108 76
imp 2078 1548
spec 176 5 615
spec 2079 1 2080
mp 170 2081 615
mp 174 2077 2082
imp 621 108
spec 97 5 615
spec 2084 1 2085
subst 1543 1 5 615 1673
mp 91 2086 2087
mp 95 615 2088
intro 2089
mp 2075 2083 2090
intro 2091
gen 2092
gen 2093
mp 258 2074 2094
intro 2095
imp 231 76
all 2097
= 1319 17
imp 2099 76
all 2100
imp 2101 76
imp 2102 76
imp 330 2103
imp 2104 76
imp 2105 76
all 2106
imp 2107 76
* 163 5
spec 215 2109 615
spec 2108 17 2110
imp 338 76
all 2112
imp 2113 76
spec 2112 1 615
imp 1326 338
* 146 261
s 2117
= 7 2118
imp 2119 76
all 2120
imp 2121 76
* 2118 1
+ 2123 5
= 2124 363
imp 2125 76
all 2126
imp 2127 76
imp 2128 76
imp 2122 2129
imp 2130 76
* 1 2118
+ 2132 5
= 363 2133
imp 2134 76
all 2135
imp 2136 76
imp 2137 76
imp 2122 2138
imp 2139 76
imp 2131 2140
all 2141
= 224 369
imp 2143 76
all 2144
imp 2145 76
imp 2146 76
imp 222 2147
imp 2148 76
= 369 233
imp 2150 76
all 2151
imp 2152 76
imp 2153 76
imp 222 2154
imp 2155 76
imp 2149 2156
all 2157
all 2158
spec 244 99 615
spec 2159 17 2160
spec 2142 5 2161
spec 2116 1 2162
mp 231 2163 615
mp 240 2115 2164
intro 2165
mp 2114 615 2166
intro 2167
gen 2168
mp 2098 2111 2169
intro 2170
dne 2171
gen 2172
gen 2173
gen 2174
mp 251 2096 2175
intro 2176
mp 230 615 1474
intro 2178
dne 2179
mp 222 615 2180
mp 228 615 615
intro 2182
intro 2183
mp 230 615 2184
intro 2185
dne 2186
spec 321 1 615
= 261 1
= 1 1487
subst 2190 224 114 615 1498
subst 2189 224 233 1499 2191
mp 234 2188 2192
intro 2193
mp 323 615 2194
intro 2195
gen 2196
mp 227 2187 2197
intro 2198
dne 2199
mp 237 2181 2200
intro 2201
intro 2202
gen 2203
gen 2204
gen 2205
gen 2206
mp 245 2177 2207
intro 2208
= 204 146
imp 2210 76
all 2211
imp 2212 76
imp 2213 76
imp 202 2214
imp 2215 76
imp 2216 76
all 2217
imp 2218 76
imp 214 2219
all 2220
= 7 146
imp 2222 76
all 2223
imp 2224 76
* 146 1
+ 2226 5
= 2227 0
imp 2228 76
all 2229
imp 2230 76
imp 2231 76
imp 2225 2232
imp 2233 76
imp 2234 76
all 2235
imp 2236 76
ind 214
+ 51 0
= 2239 0
imp 2240 76
all 2241
imp 2242 76
imp 2243 76
imp 196 2244
imp 2245 76
spec 2235 0 615
spec 196 1 615
mp 196 615 2248
* 163 0
+ 2250 0
= 2251 0
spec 2241 0 615
* 6 0
+ 2254 0
= 2255 1
mul0 163
law 2257
add0 2250
law 2259
subst 2256 2250 0 2258 2260
mp 2252 2253 2261
intro 2262
mp 2243 2249 2263
intro 2264
mp 2246 2247 2265
intro 2266
mp 2237 2238 2267
= 7 259
imp 2269 76
all 2270
imp 2271 76
+ 270 5
= 2273 198
imp 2274 76
all 2275
imp 2276 76
imp 2277 76
imp 2272 2278
imp 2279 76
imp 2280 76
all 2281
imp 2282 76
mp 208 615 615
intro 2284
intro 2285
mp 210 615 2286
intro 2287
dne 2288
= 7 262
imp 2290 76
all 2291
imp 2292 76
+ 1539 5
= 2294 259
imp 2295 76
all 2296
imp 2297 76
imp 2298 76
imp 2293 2299
imp 2300 76
imp 2301 76
all 2302
imp 2303 76
= 6 198
imp 2305 76
+ 373 1
= 2307 259
imp 2308 76
all 2309
imp 2310 76
+ 270 146
= 2312 198
imp 2313 76
all 2314
imp 2315 76
imp 2316 76
imp 2311 2317
imp 2318 76
spec 2302 6 615
= 147 259
imp 2321 76
all 2322
imp 2323 76
= 146 1
imp 2325 76
+ 965 1
= 2327 5
imp 2328 76
all 2329
imp 2330 76
imp 2326 2331
imp 1040 2332
spec 185 6 615
spec 2333 198 2334
mp 2324 2335 615
mp 2306 2336 615
mp 2311 615 2337
+ 203 6
= 2339 146
spec 2314 1 615
+ 267 146
= 2342 1
s 204
s 1521
= 2345 163
refl 2344
law 2347
subst 2346 204 17 615 2348
addS 203 5
law 2350
subst 2343 2344 146 2349 2351
mp 2340 2341 2352
intro 2353
mp 2316 2338 2354
intro 2355
mp 2319 2320 2356
intro 2357
mp 2304 615 2358
intro 2359
= 192 259
imp 2361 76
all 2362
imp 2363 76
+ 270 0
= 2365 198
imp 2366 76
all 2367
imp 2368 76
imp 2369 76
imp 2364 2370
imp 2371 76
spec 2302 0 615
spec 196 99 615
mp 2364 615 2374
* 198 163
+ 2376 0
= 2377 146
spec 2367 163 615
+ 1978 0
= 2380 1
+ 203 198
= 1818 1
+ 57 1
+ 57 146
= 2384 2385
= 1 259
= 1 146
refl 6
law 2389
subst 2388 6 198 615 2390
refl 198
law 2392
subst 2387 198 6 2391 2393
+ 51 6
refl 2395
law 2396
subst 2386 6 198 2394 2397
subst 2383 2339 146 2352 2398
mulS 198 1
law 2400
add0 2376
law 2402
subst 2381 2376 2382 2401 2403
subst 2381 2382 146 2399 2404
mp 2378 2379 2405
intro 2406
mp 2369 2375 2407
intro 2408
mp 2372 2373 2409
intro 2410
mp 2304 615 2411
intro 2412
mp 2306 2360 2413
intro 2414
dne 2415
mp 2304 615 2416
intro 2417
gen 2418
mp 207 2289 2419
intro 2420
dne 2421
intro 2422
mp 210 615 1708
intro 2424
dne 2425
mp 202 2423 2426
mp 2283 615 2427
intro 2428
gen 2429
mp 213 615 2430
intro 2431
dne 2432
intro 2433
gen 2434
mp 2221 2268 2435
gen 2436
mp 216 2209 2437
intro 2438
imp 84 196
spec 153 0 615
spec 2440 1 2441
spec 84 1 615
mp 84 2442 2443
gen 2444
mp 197 2439 2445
intro 2446
= 147 17
imp 2448 76
all 2449
imp 2450 76
spec 159 5 615
= 393 17
imp 2453 76
all 2454
imp 2455 76
imp 95 1040
imp 2456 2457
spec 1053 1 1054
spec 2458 5 2459
imp 621 76
imp 2461 1040
imp 108 2462
spec 185 5 615
spec 2463 1 2464
mp 95 2465 615
mp 178 2466 615
mp 182 2460 2467
mp 174 2468 615
mp 2451 2452 2469
intro 2470
dne 2471
intro 2472
intro 2473
gen 2474
gen 2475
mp 190 2447 2476
intro 2477
spec 168 1 615
mp 162 2479 615
= 260 99
imp 2481 76
all 2482
imp 2483 76
spec 2482 1 615
+ 259 5
= 2486 1
= 1 99
= 1 120
refl 122
law 2490
subst 2489 122 17 615 2491
refl 17
law 2493
subst 2488 17 122 2492 2494
= 2486 115
subst 1544 5 163 615 1670
+ 191 1524
+ 99 163
+ 114 6
= 1 2500
= 2500 1
+ 99 192
+ 191 5
+ 114 2504
= 2505 1
+ 191 100
+ 114 5
+ 191 2508
= 2509 192
= 115 1523
spec 15 99 615
spec 2511 1 2512
refl 2507
law 2514
subst 2510 100 1524 2513 2515
+ 114 192
+ 191 115
= 2517 2518
+ 261 8
+ 261 1
+ 5 2521
= 2520 2522
all 2523
spec 34 99 615
spec 2524 191 2525
spec 2519 1 2526
subst 2506 2507 2498 2516 2527
= 2500 115
= 6 1
+ 1 191
spec 15 1 615
spec 14 191 2532
+ 5 191
= 1 2534
= 2534 1
+ 1 0
s 2537
+ 5 0
s 2539
= 2540 163
add0 1
law 2542
refl 2538
law 2544
subst 2541 2537 1 2543 2545
addS 1 0
law 2547
subst 2536 2538 163 2546 2548
refl 2531
law 2550
subst 2535 2531 163 2549 2551
subst 2530 2531 192 2533 2552
refl 2499
law 2554
subst 2529 163 192 2553 2555
subst 2502 2503 2498 2528 2556
subst 2501 2499 2498 2557 2555
+ 191 99
+ 2559 1
+ 191 114
+ 2561 5
= 2562 1
+ 2561 1
= 2564 2518
+ 2504 1
+ 191 8
= 2566 2567
all 2568
spec 23 191 615
spec 2569 99 2570
spec 2565 1 2571
subst 2563 2507 2498 2516 2572
= 2486 13
= 259 1
+ 99 191
spec 2511 191 2512
+ 114 191
= 1 2578
= 2578 1
+ 99 0
s 2581
+ 114 0
s 2583
= 2584 163
add0 99
law 2586
refl 2582
law 2588
subst 2585 2581 99 2587 2589
addS 99 0
law 2591
subst 2580 2582 198 2590 2592
refl 2576
law 2594
subst 2579 2576 198 2593 2595
subst 2575 2576 2559 2577 2596
refl 393
law 2598
subst 2574 198 2559 2597 2599
subst 2487 2560 2498 2573 2600
subst 2487 2498 2499 2558 2601
subst 2496 163 5 2497 2602
subst 2487 122 17 2495 2603
mp 2453 2485 2604
intro 2605
mp 2484 615 2606
intro 2607
gen 2608
mp 166 2480 2609
intro 2610
dne 2611
mp 2456 615 2612
intro 2613
= 99 1
= 99 100
subst 1543 1 0 615 1673
= 1 2581
+ 17 0
add0 17
law 2620
refl 2619
law 2622
subst 2618 2619 17 2621 2623
subst 2616 0 1 2617 2624
subst 2615 25 5 615 2625
mp 37 615 2626
intro 2627
dne 2628
mp 2456 615 2629
intro 2630
mp 162 2614 2631
intro 2632
dne 2633
mp 2456 615 2634
intro 2635
gen 2636
mp 94 615 2637
intro 2638
dne 2639
intro 2640
intro 2641
gen 2642
gen 2643
mp 186 2478 2644
intro 2645
imp 182 76
= 8 146
imp 2648 76
all 2649
imp 2650 76
imp 2647 2651
all 2652
imp 176 2653
all 2654
imp 84 76
= 8 0
imp 2657 76
all 2658
imp 2659 76
imp 2656 2660
all 2661
ind 176
mp 84 615 2443
intro 2664
dne 2665
intro 2666
gen 2667
mp 2662 2663 2668
= 25 198
imp 2670 76
all 2671
imp 2672 76
= 8 259
imp 2674 76
all 2675
imp 2676 76
spec 153 1 615
spec 152 17 2678
= 115 5
imp 2680 76
all 2681
imp 2682 76
imp 2683 76
= 8 114
imp 2685 76
all 2686
imp 2687 76
imp 2684 2688
spec 2689 1 615
= 260 6
imp 2691 76
all 2692
imp 2693 76
imp 2683 2694
spec 153 17 615
spec 2695 1 2696
mp 108 2697 615
subst 1050 163 5 2497 2698
mp 2456 615 2699
intro 2700
mp 2078 2690 2701
mp 1548 2679 2702
subst 2677 163 5 2497 2703
mp 2673 615 2704
intro 2705
gen 2706
mp 166 2480 2707
intro 2708
dne 2709
mp 2651 615 2710
intro 2711
= 8 198
imp 2713 76
all 2714
imp 2715 76
spec 84 6 615
subst 2716 0 1 2617 2717
mp 2651 615 2718
intro 2719
mp 162 2712 2720
intro 2721
dne 2722
intro 2723
gen 2724
intro 2725
gen 2726
mp 2655 2669 2727
mp 177 2646 2728
intro 2729
= 163 0
imp 2731 76
= 6 163
imp 2733 76
all 2734
imp 2735 76
imp 2732 2736
imp 168 2737
all 2738
= 0 0
imp 2740 76
= 0 163
imp 2742 76
all 2743
imp 2744 76
imp 2741 2745
ind 168
refl 0
law 2748
mp 2740 615 2749
intro 2750
dne 2751
intro 2752
mp 2746 2747 2753
= 163 163
spec 2734 1 615
refl 163
law 2757
mp 2755 2756 2758
intro 2759
intro 2760
intro 2761
gen 2762
mp 2739 2754 2763
mp 169 2730 2764
intro 2765
nz 1
law 2767
+ 5 163
= 2769 2539
+ 1 6
= 2771 2537
= 6 0
imp 2772 2773
+ 1 146
= 2775 13
= 146 5
imp 2776 2777
all 2778
spec 46 163 615
spec 2779 0 2780
spec 2774 5 2781
+ 17 6
= 2783 1
+ 146 5
= 2785 1
= 1 2619
add0 5
law 2788
refl 2539
law 2790
subst 2787 2539 5 2789 2791
subst 2786 5 2539 2792 615
+ 191 13
= 1 2785
+ 191 17
+ 2796 5
= 2797 1
+ 191 18
= 2799 192
= 25 42
spec 15 5 615
spec 2801 1 2802
refl 2567
law 2804
subst 2800 8 13 2803 2805
+ 2796 1
+ 191 25
= 2807 2808
spec 2569 5 2570
spec 2809 1 2810
subst 2798 2567 2794 2806 2811
= 2785 13
spec 2801 191 2802
+ 17 191
= 1 2815
= 2815 1
s 2619
= 2818 163
refl 2540
law 2820
subst 2819 2539 5 2789 2821
addS 5 0
law 2823
subst 2817 2540 6 2822 2824
refl 2534
law 2826
subst 2816 2534 6 2825 2827
subst 2325 2534 2504 2814 2828
refl 7
law 2830
subst 2813 6 2504 2829 2831
subst 2786 2566 2794 2812 2832
subst 2795 7 2794 2833 2831
+ 5 192
+ 17 2504
= 2836 1
+ 17 192
= 2838 2808
+ 99 8
+ 5 100
= 2840 2841
all 2842
spec 34 5 615
spec 2843 191 2844
spec 2839 1 2845
subst 2837 2567 2794 2806 2846
= 2783 25
refl 2769
law 2849
subst 2848 163 192 2553 2850
subst 2784 2835 2794 2847 2851
subst 2784 2794 7 2834 2852
subst 2784 7 2539 2793 2853
mp 2770 2782 2854
mp 2731 2768 2855
mp 76 615 2856
intro 2857
gen 2858
mp 157 615 2859
intro 2860
dne 2861
intro 2862
gen 2863
mp 160 2766 2864
intro 2865
= 393 146
imp 2867 76
all 2868
imp 2869 76
spec 2868 1 615
+ 198 5
= 2872 163
= 1 122
refl 25
law 2875
subst 2874 25 5 615 2876
subst 1544 5 25 2877 1670
= 2872 1
+ 191 42
s 25
s 122
= 1 2882
= 2882 1
+ 42 191
+ 5 99
+ 2886 191
= 2887 1
+ 1 2796
= 2835 2567
spec 34 1 615
spec 33 191 2891
spec 2890 17 2892
+ 1 2815
+ 5 2576
= 2895 8
= 100 1524
spec 15 17 615
spec 2897 191 2898
refl 2894
law 2900
subst 2896 2815 2796 2899 2901
+ 2886 1
= 2903 2841
spec 23 1 615
spec 22 17 2905
spec 2904 191 2906
subst 2888 2894 2889 2902 2907
subst 2888 2889 2880 2893 2908
s 42
= 1 2887
+ 42 0
s 2912
+ 2886 0
s 2914
= 2915 163
add0 42
law 2917
refl 2913
law 2919
subst 2916 2912 42 2918 2920
addS 42 0
law 2922
subst 2888 2913 2910 2921 2923
refl 2885
law 2925
subst 2911 2885 2910 2924 2926
= 2882 163
spec 2897 1 2898
refl 2881
law 2930
subst 2928 25 42 2929 2931
subst 2884 2910 2885 2927 2932
subst 2884 2885 2880 2909 2933
subst 2883 2881 2880 2934 2931
+ 2559 5
= 2936 1
+ 191 122
= 2938 192
refl 2808
law 2940
subst 2939 25 42 2929 2941
= 2560 2507
spec 2569 17 2570
spec 2943 1 2944
subst 2937 2808 2880 2942 2945
= 2872 13
= 198 1
= 1 2576
= 2576 1
= 2582 163
refl 2818
law 2952
subst 2951 2619 17 2621 2953
addS 17 0
law 2955
subst 2950 2818 146 2954 2956
refl 2815
law 2958
subst 2949 2815 146 2957 2959
subst 2948 2815 2796 2899 2960
refl 147
law 2962
subst 2947 146 2796 2961 2963
subst 2879 2807 2880 2946 2964
subst 2879 2880 2881 2935 2965
subst 2873 25 5 2878 2966
mp 148 2871 2967
intro 2968
mp 2870 615 2969
intro 2970
gen 2971
mp 94 615 2972
intro 2973
dne 2974
intro 2975
gen 2976
gen 2977
mp 154 2866 2978
intro 2979
* 261 99
+ 2981 1
= 2982 133
imp 2983 76
all 2984
imp 2985 76
* 363 114
+ 2987 1
= 2988 2981
imp 2989 76
all 2990
imp 2991 76
* 5 99
* 114 1
+ 2993 2994
+ 2981 2995
= 2996 133
spec 2990 2995 615
* 17 114
+ 2999 57
+ 2987 3000
= 3001 473
+ 261 5
+ 363 17
= 1 3004
refl 3003
law 3006
subst 3005 3003 114 615 3007
subst 1489 114 3003 3008 1491
* 3004 5
+ 2999 3010
+ 2987 3011
* 3004 1
= 3012 3013
= 1 2508
refl 100
law 3016
subst 3015 100 17 615 3017
subst 2488 17 100 3018 2494
= 3012 1
* 99 261
+ 2993 3021
+ 743 3022
+ 57 3023
* 3003 100
* 3004 2508
= 1 3026
= 3026 1
+ 5 261
* 3029 1524
+ 17 363
+ 5 114
* 3031 3032
= 3033 1
+ 57 2993
+ 743 3021
+ 3035 3036
* 5 17
+ 3038 2999
* 114 363
+ 1076 3040
+ 3039 3041
= 3042 1
+ 2993 3036
+ 57 3044
+ 2999 3041
+ 3038 3046
+ 3038 1
= 3047 3048
+ 1076 1
+ 2999 3050
+ 2999 1
+ 1076 3052
= 3051 3053
+ 3021 8
+ 3021 1
+ 5 3056
= 3055 3057
all 3058
spec 34 2993 615
spec 3059 743 3060
spec 3054 3021 3061
refl 3045
law 3063
subst 3049 3044 3023 3062 3064
+ 3039 1
+ 3038 3052
= 3066 3067
* 17 99
+ 3069 5
+ 3070 1
+ 3069 8
= 3071 3072
all 3073
spec 23 57 615
spec 3074 2993 3075
spec 3068 3036 3076
subst 3043 3045 3024 3065 3077
* 5 1524
* 261 1524
+ 3079 3080
* 17 3032
* 363 3032
+ 3082 3083
= 3084 1
+ 3035 3080
+ 3039 3083
= 3087 3066
= 3083 1
* 261 1
+ 3090 2981
* 363 5
+ 3092 2987
= 3093 1
+ 743 2981
+ 1076 2987
= 3096 3050
* 363 1
= 3098 834
spec 59 261 615
spec 3099 99 3100
refl 3095
law 3102
subst 3097 2981 3021 3101 3103
+ 1 2987
= 3093 3105
spec 3099 1 3100
refl 3091
law 3108
subst 3106 3090 743 3107 3109
subst 3094 3095 3036 3104 3110
* 363 8
+ 3092 3098
= 3112 3113
* 369 8
* 369 5
* 369 1
+ 3116 3117
= 3115 3118
all 3119
spec 67 261 615
spec 3120 1 3121
spec 3114 99 3122
subst 3089 3091 3036 3111 3123
refl 3086
law 3125
subst 3088 3080 3036 3124 3126
+ 1 3083
= 3084 3128
= 3082 1
+ 52 2993
+ 62 2999
+ 1 2999
= 3132 3133
* 1 17
= 63 3135
spec 59 5 615
spec 3136 1 3137
refl 3131
law 3139
subst 3134 52 57 3138 3140
* 99 8
* 99 1
+ 135 3143
= 3142 3144
all 3145
spec 67 5 615
spec 3146 1 3147
spec 65 99 3148
subst 3130 3131 3035 3141 3149
refl 3081
law 3151
subst 3129 3079 3035 3150 3152
subst 3085 3086 3037 3127 3153
* 3031 1
+ 63 3098
= 3155 3156
* 122 1
+ 3143 52
= 3158 3159
all 3160
spec 73 5 615
spec 3161 261 3162
spec 3157 1524 3163
subst 3034 3081 3037 3154 3164
subst 3034 3037 3024 3078 3165
* 3029 100
* 3031 2508
= 3168 3155
refl 3167
law 3170
subst 3169 100 1524 2513 3171
* 1 2508
= 3026 3173
+ 363 1
+ 1 363
= 3175 3176
spec 15 261 615
spec 3177 5 3178
refl 3025
law 3180
subst 3174 3003 3029 3179 3181
subst 3028 3167 3030 3172 3182
subst 3028 3030 3024 3166 3183
subst 3027 3025 3024 3184 3181
+ 743 2993
+ 57 3186
+ 3021 3187
+ 1076 2999
+ 3038 3189
+ 3040 3190
= 3191 1
+ 3021 3186
+ 57 3193
+ 3040 3189
+ 3038 3195
= 3196 3048
= 3195 1
+ 3021 2993
+ 743 3199
+ 3040 2999
+ 1076 3201
= 3202 3050
+ 3040 1
+ 1 3040
= 3204 3205
spec 15 3021 615
spec 3206 2993 3207
refl 3200
law 3209
subst 3203 3199 3022 3208 3210
+ 3040 3050
+ 1076 3204
= 3212 3213
* 261 369
+ 3215 8
+ 3215 1
+ 5 3217
= 3216 3218
all 3219
spec 34 3021 615
spec 3220 743 3221
spec 3214 2993 3222
subst 3198 3200 3023 3211 3223
refl 3194
law 3225
subst 3197 3193 3023 3224 3226
+ 3040 3048
+ 3038 3204
= 3228 3229
spec 3220 57 3221
spec 3230 3186 3231
subst 3192 3194 3024 3227 3232
* 3003 1
+ 2993 3234
+ 3021 3235
+ 3040 3011
= 3237 3204
= 3011 1
+ 57 743
+ 2993 3240
+ 3038 1076
+ 2999 3242
= 3243 1
+ 2993 743
+ 57 3245
+ 2999 1076
+ 3038 3247
= 3248 3048
= 3052 3133
spec 15 2993 615
spec 3250 743 3251
refl 3246
law 3253
subst 3249 3245 3186 3252 3254
+ 2999 3048
= 3256 3067
spec 3059 57 3060
spec 3257 743 3258
subst 3244 3246 3187 3255 3259
= 3011 3052
= 3010 1
* 3029 1
* 3031 5
= 3264 1
+ 52 3090
+ 62 3092
= 3267 1
+ 57 3090
+ 3038 3092
= 3270 3048
refl 3269
law 3272
subst 3271 3090 743 3107 3273
+ 1 3092
= 3267 3275
refl 3266
law 3277
subst 3276 52 57 3138 3278
subst 3268 3269 3240 3274 3279
spec 3157 1 3163
subst 3265 3266 3240 3280 3281
= 3010 57
refl 3234
law 3284
subst 3283 3003 3029 3179 3285
subst 3262 3263 3240 3282 3286
refl 3235
law 3288
subst 3261 3234 3240 3287 3289
subst 3239 3241 3187 3260 3290
refl 3236
law 3292
subst 3238 3235 3187 3291 3293
+ 1 3011
= 3012 3295
+ 2981 3235
refl 3297
law 3298
subst 3296 2981 3021 3101 3299
subst 3020 3236 3188 3294 3300
subst 3020 3188 3024 3233 3301
subst 3020 3024 3025 3185 3302
subst 3014 100 17 3019 3303
subst 3002 3003 114 3009 3304
mp 2997 2998 3305
intro 3306
mp 2992 615 3307
intro 3308
gen 3309
mp 103 615 3310
intro 3311
dne 3312
mp 2986 615 3313
intro 3314
gen 3315
mp 118 615 3316
intro 3317
dne 3318
intro 3319
intro 3320
gen 3321
gen 3322
gen 3323
gen 3324
mp 145 2980 3325
intro 3326
+ 261 99
+ 3328 1
= 3329 120
imp 3330 76
all 3331
imp 3332 76
+ 363 114
+ 3334 1
= 3335 3328
imp 3336 76
all 3337
imp 3338 76
+ 3328 8
= 3340 120
spec 3337 8 615
+ 3334 18
= 3343 1524
+ 3004 1
= 3343 3345
= 3343 1
+ 99 261
+ 5 3348
+ 1 3349
+ 3003 100
+ 3004 2508
= 1 3352
= 3352 1
+ 3029 1524
+ 3031 3032
= 3356 1
+ 1 3348
+ 5 3358
spec 2843 1 2844
spec 32 3348 3360
+ 261 1524
+ 5 3362
+ 363 3032
+ 17 3364
= 3365 25
= 3364 1
+ 1 3328
+ 5 3334
= 3369 8
spec 3177 99 3178
refl 3368
law 3372
subst 3370 3328 3348 3371 3373
+ 363 8
+ 5 3175
= 3375 3376
+ 369 8
+ 5 1023
= 3378 3379
all 3380
spec 34 261 615
spec 3381 1 3382
spec 3377 99 3383
subst 3367 3368 3358 3374 3384
refl 3363
law 3386
subst 3366 3362 3358 3385 3387
+ 3031 1
+ 17 3175
= 3389 3390
+ 122 1
= 3392 2840
all 3393
spec 23 5 615
spec 3394 261 3395
spec 3391 1524 3396
subst 3357 3363 3359 3388 3397
subst 3357 3359 3350 3361 3398
+ 3029 100
+ 3031 2508
= 3401 3389
refl 3400
law 3403
subst 3402 100 1524 2513 3404
+ 1 2508
= 3352 3406
refl 3351
law 3408
subst 3407 3003 3029 3179 3409
subst 3354 3400 3355 3405 3410
subst 3354 3355 3350 3399 3411
subst 3353 3351 3350 3412 3409
+ 3348 13
+ 114 363
+ 5 17
+ 3415 3416
= 3417 1
+ 1 3029
+ 99 3419
+ 5 3031
+ 114 3421
= 3422 1
+ 99 3029
+ 1 3424
+ 114 3031
+ 5 3426
= 3427 8
+ 114 25
+ 17 115
= 3429 3430
spec 2524 5 2525
spec 3431 261 3432
refl 3425
law 3434
subst 3428 3424 3349 3433 3435
+ 114 8
+ 5 115
= 3437 3438
spec 2524 1 2525
spec 3439 3029 3440
subst 3423 3425 3350 3436 3441
+ 261 13
+ 99 3443
+ 363 3416
+ 114 3445
= 3446 115
= 3445 1
+ 1 3003
+ 5 3004
= 3450 8
refl 3449
law 3452
subst 3451 3003 3029 3179 3453
spec 3377 5 3383
subst 3448 3449 3419 3454 3455
refl 3444
law 3457
subst 3447 3443 3419 3456 3458
+ 3415 1
+ 114 3175
= 3460 3461
+ 3003 1
= 3463 2520
all 3464
spec 23 99 615
spec 3465 261 3466
spec 3462 13 3467
subst 3418 3444 3420 3459 3468
subst 3418 3420 3350 3442 3469
+ 3348 8
+ 3415 18
= 3472 3460
refl 3471
law 3474
subst 3473 8 13 2803 3475
+ 1 18
= 3343 3477
refl 3340
law 3479
subst 3478 3328 3348 3371 3480
subst 3347 3471 3414 3476 3481
subst 3347 3414 3350 3470 3482
subst 3347 3350 3351 3413 3483
subst 3346 100 17 3019 3484
subst 3344 3003 114 3009 3485
mp 3341 3342 3486
intro 3487
mp 3339 615 3488
intro 3489
gen 3490
mp 103 615 3491
intro 3492
dne 3493
mp 3333 615 3494
intro 3495
gen 3496
mp 118 615 3497
intro 3498
dne 3499
intro 3500
intro 3501
gen 3502
gen 3503
gen 3504
gen 3505
mp 132 3327 3506
intro 3507
= 115 17
imp 3509 76
all 3510
imp 3511 76
= 2521 99
imp 3513 76
all 3514
imp 3515 76
= 3437 17
spec 3514 8 615
+ 261 18
= 3519 1
= 3519 13
= 1 114
+ 261 17
= 1 3523
refl 2508
law 3525
subst 3524 2508 99 615 3526
refl 99
law 3528
subst 3522 99 2508 3527 3529
+ 1 3032
+ 2508 1
+ 3523 5
= 1 3533
= 3533 1
+ 3032 1
+ 17 261
+ 3537 5
= 3538 1
+ 5 1523
spec 32 114 3360
+ 17 3003
= 3542 25
= 2521 1528
spec 15 114 615
spec 3544 1 3545
refl 3438
law 3547
subst 3543 115 1523 3546 3548
+ 3537 1
+ 17 2521
= 3550 3551
spec 3394 114 3395
spec 3552 1 3553
subst 3539 3438 3540 3549 3554
subst 3539 3540 3531 3541 3555
= 3533 13
spec 3544 5 3545
refl 3532
law 3559
subst 3557 2508 3032 3558 3560
subst 3535 3536 3531 3556 3561
subst 3534 3532 3531 3562 3560
+ 114 13
+ 261 3416
= 3565 1
+ 5 3523
= 3567 8
refl 3406
law 3569
subst 3568 2508 3032 3558 3570
all 3377
spec 34 114 615
spec 3572 1 3573
spec 2523 5 3574
subst 3566 3406 3531 3571 3575
= 3519 2521
refl 3437
law 3578
subst 3577 8 13 2803 3579
subst 3520 3564 3531 3576 3580
subst 3520 3531 3532 3563 3581
subst 3521 2508 99 3530 3582
subst 3520 100 17 3019 3583
mp 3517 3518 3584
intro 3585
mp 3516 615 3586
intro 3587
gen 3588
mp 103 615 3589
intro 3590
dne 3591
mp 3512 615 3592
intro 3593
gen 3594
mp 103 615 3595
intro 3596
dne 3597
intro 3598
intro 3599
gen 3600
gen 3601
gen 3602
mp 113 3508 3603
intro 3604
= 2539 1
spec 93 0 615
= 2619 1
subst 3608 5 1 615 2789
mp 3606 3607 3609
intro 3610
intro 3611
gen 3612
gen 3613
mp 98 3605 3614
intro 3615
= 2531 163
spec 87 191 615
= 1 6
subst 3619 163 192 2553 2758
subst 2536 192 163 3620 2533
mp 3617 3618 3621
intro 3622
gen 3623
mp 90 3616 3624
intro 3625
spec 82 1 615
spec 3 1 615
mp 3 3627 3628
intro 3629
gen 3630
mp 85 3626 3631
intro 3632
= 2537 1
spec 77 0 615
mp 3634 3635 2543
intro 3636
gen 3637
mp 80 3633 3638
intro 3639
+ 99 17
* 3641 5
= 3642 1
* 1 18
* 5 3641
= 3645 1
+ 3135 57
+ 2993 3038
= 3648 1
+ 63 57
+ 135 3038
+ 135 1
= 3651 3652
spec 59 1 615
spec 58 5 3654
refl 3650
law 3656
subst 3653 57 52 3655 3657
+ 1 3038
= 3648 3659
spec 58 17 3654
refl 3647
law 3662
subst 3660 3135 63 3661 3663
subst 3649 3650 70 3658 3664
* 5 100
+ 2993 52
= 3666 3667
spec 67 1 615
spec 66 17 3669
spec 3668 5 3670
subst 3646 3647 70 3665 3671
* 3641 1
* 1 3641
= 3673 3674
spec 59 18 615
spec 3675 1 3676
subst 3643 3644 70 3672 3677
gen 3678
gen 3679
gen 3680
mp 74 3640 3681
intro 3682
* 17 2769
* 17 163
+ 62 3685
= 3684 3686
imp 65 3687
all 3688
* 5 2537
+ 52 485
= 3690 3691
ind 65
* 17 2539
= 3694 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 3698 3699
* 17 0
= 1 3701
mul0 5
law 3703
refl 485
law 3705
subst 3702 485 0 3704 3706
refl 3697
law 3708
subst 3700 0 485 3707 3709
= 1 3698
add0 52
law 3712
subst 3711 3697 52 3713 3709
subst 3696 3697 3691 3710 3714
= 3694 63
refl 3690
law 3717
subst 3716 2537 1 2543 3718
subst 3695 52 3691 3715 3719
mp 3692 3693 3720
* 99 2783
= 3722 1
* 17 9
s 18
* 99 3725
= 3726 1
+ 61 17
* 99 18
+ 3729 99
= 3730 1
+ 64 17
* 99 17
+ 3733 135
+ 3734 99
= 3735 1
+ 63 17
+ 62 3737
+ 135 99
+ 3733 3739
+ 3733 1
= 3740 3741
* 99 6
= 1 3743
mulS 17 1
law 3745
refl 3685
law 3747
subst 3744 3685 3737 3746 3748
refl 3738
law 3750
subst 3742 3737 3685 3749 3751
+ 3734 1
+ 3733 3652
= 3753 3754
* 114 99
+ 3756 5
+ 3757 1
+ 3756 8
= 3758 3759
all 3760
spec 23 62 615
spec 3761 63 3762
spec 3755 17 3763
subst 3736 3738 3686 3752 3764
= 3730 1524
refl 3728
law 3767
subst 3766 61 64 615 3768
subst 3731 3732 3686 3765 3769
mulS 17 8
law 3771
subst 3727 3728 3686 3770 3772
= 3722 3143
addS 5 1
law 3775
refl 3684
law 3777
subst 3774 2769 9 3776 3778
subst 3723 3724 3686 3773 3779
intro 3780
gen 3781
mp 3689 3721 3782
gen 3783
gen 3784
mp 68 3683 3785
intro 3786
* 5 163
= 3788 2109
imp 58 3789
all 3790
= 515 48
ind 58
= 485 1
* 0 5
= 1 3795
spec 49 1 615
refl 48
law 3798
subst 3796 48 0 3797 3799
subst 3794 0 48 3800 623
mp 3792 3793 3801
* 17 6
= 3803 1
+ 52 5
+ 62 17
= 3806 1
+ 57 5
* 6 17
= 1 3809
spec 55 1 615
spec 54 5 3811
refl 2109
law 3813
subst 3810 2109 3808 3812 3814
= 3806 42
refl 3805
law 3817
subst 3816 52 57 615 3818
subst 3807 3808 2109 3815 3819
mulS 5 1
law 3821
subst 3804 3805 2109 3820 3822
intro 3823
gen 3824
mp 3791 3802 3825
gen 3826
mp 60 3787 3827
intro 3828
* 6 163
+ 3788 163
= 3830 3831
imp 54 3832
all 3833
+ 515 0
= 2250 3835
ind 54
= 2254 1
= 0 1
+ 485 0
= 1 3840
add0 515
law 3842
refl 3835
law 3844
subst 3841 3835 515 3843 3845
= 1 485
refl 515
law 3848
subst 3847 515 0 623 3849
subst 3839 515 3835 3846 3850
subst 3838 0 3835 3851 2258
mp 3836 3837 3852
* 146 6
= 3854 1
* 146 5
+ 3856 146
= 3857 1
+ 53 6
+ 62 5
+ 3860 146
= 3861 1
+ 53 5
s 3863
+ 3860 17
s 3865
= 3866 1
+ 3805 1
s 3868
+ 3806 5
s 3870
= 3871 1
+ 3805 163
+ 3806 6
= 3874 2771
= 1 3803
refl 3788
law 3877
subst 3876 3788 3805 3822 3878
refl 3873
law 3880
subst 3875 3805 3788 3879 3881
= 1 3874
addS 3805 1
law 3884
subst 3883 3873 3869 3885 3881
subst 3872 3873 3831 3882 3886
= 3866 163
+ 3860 1
+ 3699 5
= 3889 3890
+ 3733 5
+ 3892 1
+ 3741 5
= 3893 3894
all 3895
spec 29 52 615
spec 3896 1 3897
spec 3891 5 3898
refl 3864
law 3900
subst 3888 3863 3868 3899 3901
subst 3867 3869 3831 3887 3902
addS 53 5
law 3904
subst 3862 3864 3831 3903 3905
= 3857 2775
subst 3907 51 53 615 2397
subst 3858 3859 3831 3906 3908
mulS 6 1
law 3910
subst 3855 2395 3831 3909 3911
intro 3912
gen 3913
mp 3834 3853 3914
gen 3915
mp 56 3829 3916
intro 3917
* 0 163
= 3919 0
imp 49 3920
all 3921
* 0 0
= 3923 0
ind 49
mul0 0
law 3926
mp 3924 3925 3927
* 0 6
= 3929 1
+ 48 0
+ 3795 0
= 3932 1
add0 48
law 3934
subst 3933 48 0 615 3935
mulS 0 1
law 3937
subst 3930 3931 0 3936 3938
intro 3939
gen 3940
mp 3922 3928 3941
mp 50 3918 3942
intro 3943
= 100 25
imp 3945 1520
= 115 8
= 114 5
imp 3947 3948
all 3949
spec 40 17 615
spec 3950 5 3951
spec 3946 1 3952
= 122 1
= 2886 1
spec 14 5 2532
subst 3955 13 8 3956 615
subst 3954 42 8 3957 2929
mp 36 3953 3958
intro 3959
gen 3960
gen 3961
gen 3962
mp 47 3944 3963
intro 3964
+ 17 163
= 3966 2769
imp 3967 37
imp 38 3968
all 3969
= 2539 2537
imp 3971 91
ind 38
subst 3608 2537 1 2543 615
subst 621 2539 1 3974 2792
intro 3975
mp 3972 3973 3976
= 2881 9
inj 25 8
law 3979
+ 99 6
= 3981 1
subst 3982 2769 9 3776 615
= 1 3981
addS 17 1
law 3985
refl 3966
law 3987
subst 3984 3966 2881 3986 3988
subst 2884 3966 9 3983 3989
mp 3978 3980 3990
mp 36 615 3991
intro 3992
intro 3993
gen 3994
mp 3970 3977 3995
gen 3996
gen 3997
mp 41 3965 3998
intro 3999
+ 99 18
= 4001 1
+ 3641 5
= 4003 1
+ 3416 1
+ 17 99
+ 4006 1
+ 17 100
= 4007 4008
spec 3394 17 3395
spec 4009 1 4010
= 4003 13
spec 2897 5 2898
refl 19
law 4014
subst 4012 18 3416 4013 4015
subst 4004 4005 31 4011 4016
= 1 4003
+ 3641 1
+ 99 25
= 4019 4020
= 3532 3437
all 4022
spec 23 17 615
spec 4023 5 4024
spec 4021 1 4025
subst 4018 19 20 4026 4015
subst 4002 19 31 4017 4027
gen 4028
gen 4029
gen 4030
mp 35 4000 4031
intro 4032
+ 17 13
+ 122 17
= 1 4035
spec 4023 1 4024
spec 3393 5 4037
refl 26
law 4039
subst 4036 26 4034 4038 4040
= 4001 100
refl 20
law 4043
subst 4042 8 13 2803 4044
subst 4002 4034 26 4041 4045
subst 4004 20 26 4046 4026
gen 4047
gen 4048
gen 4049
mp 30 4033 4050
intro 4051
+ 18 163
+ 17 2769
= 4053 4054
imp 21 4055
all 4056
+ 8 0
+ 5 2537
= 4058 4059
ind 21
+ 18 0
= 4062 1
= 18 25
= 1 2539
refl 2537
law 4066
subst 4065 2537 1 2543 4067
refl 8
law 4069
subst 4064 1 2537 4068 4070
add0 8
law 4072
subst 4063 8 4059 4071 4073
mp 4060 4061 4074
+ 3641 6
= 4076 1
s 19
s 4003
= 4079 1
s 20
s 4001
= 4082 1
+ 17 9
+ 99 3725
= 4085 100
= 1 2783
subst 4087 2769 9 3776 2850
refl 4084
law 4089
subst 4086 9 2769 4088 4090
= 1 4085
addS 17 8
law 4093
subst 4092 4084 4081 4094 4090
subst 4083 4084 4054 4091 4095
= 4079 163
refl 4078
law 4098
subst 4097 19 20 615 4099
subst 4080 4081 4054 4096 4100
addS 18 1
law 4102
subst 4077 4078 4054 4101 4103
intro 4104
gen 4105
mp 4057 4075 4106
gen 4107
gen 4108
mp 24 4052 4109
intro 4110
+ 163 5
= 2769 4112
imp 14 4113
all 4114
= 2537 2
ind 14
+ 0 5
= 1 4118
refl 2
law 4120
subst 4119 2 1 3628 4121
subst 3606 1 2 4122 2543
mp 4116 4117 4123
= 3725 1
s 13
+ 6 17
= 1 4127
spec 11 1 615
spec 10 5 4129
refl 4112
law 4131
subst 4128 4112 4126 4130 4132
= 3725 163
refl 9
law 4135
subst 4134 8 13 615 4136
subst 4125 4126 4112 4133 4137
subst 2784 9 4112 4138 3776
intro 4139
gen 4140
mp 4115 4124 4141
gen 4142
mp 16 4111 4143
intro 4144
+ 6 163
s 2769
= 4146 4147
imp 10 4148
all 4149
+ 163 0
= 4151 2538
ind 10
+ 6 0
= 4154 1
subst 2733 1 2537 4068 2758
add0 163
law 4157
subst 4155 163 2538 4156 4158
mp 4152 4153 4159
+ 146 6
= 4161 1
s 7
s 2785
= 4164 1
s 9
s 3725
= 4167 163
refl 4166
law 4169
subst 4168 9 2769 4088 4170
= 4164 163
refl 4163
law 4173
subst 4172 7 9 615 4174
subst 4165 4166 4147 4171 4175
addS 6 1
law 4177
subst 4162 4163 4147 4176 4178
intro 4179
gen 4180
mp 4150 4160 4181
gen 4182
mp 12 4145 4183
intro 4184
+ 0 163
= 4186 163
imp 3 4187
all 4188
+ 0 0
= 4190 0
ind 3
add0 0
law 4193
mp 4191 4192 4194
+ 0 6
= 4196 1
s 2
s 4118
= 4199 163
refl 4198
law 4201
subst 4200 2 1 615 4202
addS 0 1
law 4204
subst 4197 4198 163 4203 4205
intro 4206
gen 4207
mp 4189 4195 4208
mp 4 4185 4209"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * 0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)))))))) → (n1 = 0)))) :=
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
