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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 3 0
imp 27 7
s 11
+ 29 3
* 5 11
= 30 31
imp 32 7
all 33
imp 34 7
imp 28 35
imp 26 36
all 37
all 38"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 2 5
imp 73 68
all 74
imp 75 68
all 76
= 5 1
= 25 5
imp 79 68
all 80
imp 81 68
imp 78 82
all 83
all 84
v n3
+ 86 1
= 87 17
imp 88 68
all 89
imp 90 68
= 87 5
imp 92 68
all 93
imp 94 68
imp 82 95
imp 91 96
all 97
all 98
all 99
v n4
+ 101 1
= 102 86
imp 103 68
all 104
imp 105 68
+ 101 17
+ 107 1
+ 86 5
= 108 109
imp 110 68
all 111
imp 112 68
imp 82 113
imp 106 114
all 115
all 116
all 117
all 118
* 101 17
+ 120 1
* 86 5
= 121 122
imp 123 68
all 124
imp 125 68
imp 82 126
imp 106 127
all 128
all 129
all 130
all 131
= 1 0
imp 133 68
s 1
= 5 135
imp 136 68
all 137
imp 138 68
imp 134 139
all 140
imp 78 68
s 17
+ 143 1
= 144 5
imp 145 68
all 146
imp 147 68
imp 142 148
imp 82 149
all 150
all 151
s 101
+ 153 1
= 154 86
imp 155 68
all 156
imp 157 68
+ 39 1
= 159 17
imp 160 68
all 161
imp 162 68
s 120
+ 164 1
= 165 122
imp 166 68
all 167
imp 168 68
imp 82 169
imp 163 170
imp 158 171
all 172
all 173
all 174
all 175
* 39 5
s 177
+ 178 1
= 179 54
imp 180 68
all 181
imp 182 68
= 7 178
imp 184 68
all 185
imp 186 68
* 39 17
s 188
= 144 189
imp 190 68
all 191
imp 192 68
+ 189 1
= 194 5
imp 195 68
all 196
imp 197 68
imp 198 148
imp 193 199
s 86
+ 201 1
= 202 17
imp 203 68
all 204
imp 205 68
= 202 5
imp 207 68
all 208
imp 209 68
imp 82 210
imp 206 211
all 212
s 40
hyp
spec 99 135 215
spec 213 214 216
spec 200 44 217
= 135 214
= 6 1
imp 220 148
spec 84 135 215
spec 221 214 222
= 1 178
= 178 1
+ 1 39
spec 15 1 215
spec 14 39 227
+ 5 39
= 1 229
= 229 1
+ 1 0
s 232
+ 5 0
s 234
= 235 135
add0 1
law 237
refl 233
law 239
subst 236 232 1 238 240
addS 1 0
law 242
subst 231 233 135 241 243
refl 226
law 245
subst 230 226 135 244 246
= 178 135
spec 41 1 215
refl 214
law 250
subst 248 40 1 249 251
subst 225 135 226 247 252
subst 225 226 159 228 253
subst 224 214 159 254 251
subst 220 226 159 228 247
subst 220 159 214 255 256
mp 219 223 257
mp 187 218 258
+ 54 1
= 260 54
imp 261 68
all 262
imp 263 68
* 86 17
= 194 265
imp 266 68
all 267
imp 268 68
+ 265 1
= 270 5
imp 271 68
all 272
imp 273 68
imp 274 198
imp 269 275
* 39 86
s 277
+ 278 1
= 279 17
imp 280 68
all 281
imp 282 68
= 279 5
imp 284 68
all 285
imp 286 68
imp 82 287
imp 283 288
all 289
spec 99 214 215
spec 290 44 291
spec 276 44 292
= 159 5
imp 294 68
all 295
imp 296 68
s 39
+ 298 1
= 299 17
imp 300 68
all 301
imp 302 68
= 299 86
imp 304 68
all 305
imp 306 68
= 194 122
imp 308 68
all 309
imp 310 68
imp 82 311
imp 163 312
imp 307 313
= 299 101
imp 315 68
all 316
imp 317 68
* 101 5
= 194 319
imp 320 68
all 321
imp 322 68
imp 82 323
imp 163 324
imp 318 325
all 326
all 314
all 328
spec 175 39 215
spec 329 5 330
spec 327 1 331
spec 314 1 332
= 44 86
imp 334 68
all 335
imp 336 68
= 1 39
imp 338 68
= 1 17
imp 339 340
imp 337 341
all 342
imp 343 68
imp 303 344
mp 303 215 215
intro 346
intro 347
mp 345 215 348
intro 349
dne 350
mp 303 333 351
= 0 1
imp 353 68
imp 354 297
imp 76 355
spec 151 0 215
spec 356 1 357
spec 76 1 215
mp 76 358 359
refl 0
law 361
subst 133 0 1 215 362
mp 133 215 363
intro 364
mp 354 360 365
mp 297 352 366
spec 71 1 215
mp 71 367 368
mp 183 293 369
= 44 44
= 54 1
imp 372 274
spec 84 44 215
spec 373 44 374
refl 44
law 376
mp 371 375 377
mp 264 370 378
mp 183 259 379
intro 380
intro 381
gen 382
gen 383
intro 384
* 153 17
+ 386 1
= 387 122
imp 388 68
all 389
imp 390 68
= 165 386
imp 392 68
all 393
imp 394 68
v n5
* 396 86
s 397
+ 398 1
s 396
* 400 86
= 399 401
imp 402 68
all 403
imp 404 68
+ 401 1
= 406 5
imp 407 68
all 408
imp 409 68
= 399 5
imp 411 68
all 412
imp 413 68
imp 410 414
imp 405 415
v n6
* 417 101
s 418
+ 419 1
= 420 17
imp 421 68
all 422
imp 423 68
= 420 5
imp 425 68
all 426
imp 427 68
imp 82 428
imp 424 429
all 430
* 201 5
s 122
spec 99 433 215
spec 431 432 434
spec 416 55 435
+ 120 39
+ 437 1
= 438 386
imp 439 68
all 440
imp 441 68
= 165 437
imp 443 68
all 444
imp 445 68
+ 397 39
= 399 447
imp 448 68
all 449
imp 450 68
+ 447 1
= 452 5
imp 453 68
all 454
imp 455 68
imp 456 414
imp 451 457
+ 122 39
spec 431 459 434
spec 458 432 460
= 433 459
= 164 1
imp 463 414
spec 84 433 215
spec 464 459 465
* 5 86
+ 39 467
= 1 437
= 437 1
+ 467 39
* 17 101
+ 472 1
+ 1 472
= 473 474
spec 15 467 215
spec 475 39 476
= 437 226
* 101 1
* 1 101
= 479 480
spec 51 86 215
spec 481 5 482
refl 459
law 484
subst 478 122 467 483 485
subst 470 471 468 477 486
subst 469 459 468 487 485
s 467
+ 472 39
= 1 490
= 490 1
+ 467 0
s 493
+ 472 0
s 495
= 496 135
add0 467
law 498
refl 494
law 500
subst 497 493 467 499 501
addS 467 0
law 503
subst 492 494 489 502 504
refl 471
law 506
subst 491 471 489 505 507
= 164 135
refl 433
law 510
subst 509 122 467 483 511
subst 463 489 471 508 512
subst 463 471 468 477 513
subst 463 468 459 488 514
mp 462 466 515
mp 446 461 516
+ 120 17
+ 518 1
= 519 386
imp 520 68
all 521
imp 522 68
= 438 518
imp 524 68
all 525
imp 526 68
+ 397 86
= 452 528
imp 529 68
all 530
imp 531 68
+ 528 1
= 533 5
imp 534 68
all 535
imp 536 68
imp 537 456
imp 532 538
+ 418 39
+ 540 1
= 541 17
imp 542 68
all 543
imp 544 68
= 541 5
imp 546 68
all 547
imp 548 68
imp 82 549
imp 545 550
all 551
+ 122 5
spec 99 459 215
spec 552 553 554
spec 539 432 555
= 121 120
imp 557 68
all 558
imp 559 68
+ 397 1
= 561 397
imp 562 68
all 563
imp 564 68
+ 397 5
= 452 566
imp 567 68
all 568
imp 569 68
imp 297 570
imp 565 571
+ 418 1
= 573 418
imp 574 68
all 575
imp 576 68
+ 418 17
+ 578 1
+ 418 5
= 579 580
imp 581 68
all 582
imp 583 68
imp 82 584
imp 577 585
all 586
v n7
* 588 396
+ 589 1
= 590 86
imp 591 68
all 592
imp 593 68
+ 589 17
+ 595 1
= 596 109
imp 597 68
all 598
imp 599 68
imp 82 600
imp 594 601
all 602
all 603
spec 118 122 215
spec 604 122 605
spec 587 39 606
spec 572 5 607
spec 71 122 215
mp 560 608 609
mp 163 610 215
mp 527 556 611
= 553 432
= 518 1
imp 614 537
spec 84 553 215
spec 615 432 616
+ 5 467
= 1 386
= 386 1
+ 39 86
* 621 5
+ 39 101
* 623 17
= 624 1
+ 177 122
+ 188 120
= 627 1
+ 5 122
+ 17 120
= 630 25
refl 629
law 632
subst 631 122 467 483 633
+ 1 120
= 627 635
spec 41 5 215
refl 626
law 638
subst 636 177 5 637 639
subst 628 629 618 634 640
* 623 1
+ 40 479
= 642 643
+ 39 5
* 645 1
+ 40 44
= 646 647
all 648
spec 65 39 215
spec 649 86 650
spec 644 5 651
subst 625 626 618 641 652
* 1 17
= 386 654
= 153 1
+ 86 39
+ 1 101
= 102 658
spec 15 86 215
spec 659 39 660
+ 101 39
= 1 662
= 662 1
+ 86 0
s 665
+ 101 0
s 667
= 668 135
add0 86
law 670
refl 666
law 672
subst 669 665 86 671 673
addS 86 0
law 675
subst 664 666 201 674 676
refl 657
law 678
subst 663 657 201 677 679
subst 656 657 621 661 680
refl 432
law 682
subst 655 201 621 681 683
subst 620 622 618 653 684
subst 619 432 618 685 683
+ 467 5
spec 475 5 476
+ 1 17
= 518 689
refl 553
law 691
subst 690 122 467 483 692
subst 614 687 618 688 693
subst 614 618 432 686 694
mp 613 617 695
mp 523 612 696
mp 442 517 697
mp 395 436 698
+ 400 1
= 700 101
imp 701 68
all 702
imp 703 68
= 406 319
imp 705 68
all 706
imp 707 68
imp 95 708
imp 704 709
s 417
+ 711 1
= 712 396
imp 713 68
all 714
imp 715 68
* 711 17
+ 717 1
* 396 5
= 718 719
imp 720 68
all 721
imp 722 68
imp 82 723
imp 716 724
all 725
s 588
+ 727 1
= 728 86
imp 729 68
all 730
imp 731 68
* 727 17
+ 733 1
= 734 122
imp 735 68
all 736
imp 737 68
imp 82 738
imp 732 739
all 740
all 741
spec 131 201 215
spec 742 17 743
spec 726 5 744
spec 710 1 745
mp 158 746 215
mp 82 747 215
mp 391 699 748
intro 749
intro 750
intro 751
gen 752
gen 753
gen 754
gen 755
mp 176 385 756
intro 757
spec 140 1 215
mp 134 759 215
spec 156 1 215
+ 153 5
= 762 1
= 1 86
= 1 107
refl 109
law 766
subst 765 109 17 215 767
refl 17
law 769
subst 764 17 109 768 770
= 762 102
refl 5
law 773
subst 340 5 135 215 774
+ 1 86
+ 39 776
+ 86 135
+ 101 6
= 1 779
= 779 1
+ 86 159
+ 101 645
= 783 1
+ 39 87
+ 101 5
+ 39 786
= 787 159
spec 659 1 660
refl 785
law 790
subst 788 87 776 789 791
+ 101 159
+ 39 102
= 793 794
+ 396 8
+ 396 1
+ 5 797
= 796 798
all 799
spec 34 86 215
spec 800 39 801
spec 795 1 802
subst 784 785 777 792 803
= 779 102
refl 778
law 806
subst 805 135 159 256 807
subst 781 782 777 804 808
subst 780 778 777 809 807
+ 621 1
+ 623 5
= 812 1
+ 623 1
= 814 794
+ 645 1
+ 39 8
= 816 817
all 818
spec 23 39 215
spec 819 86 820
spec 815 1 821
subst 813 785 777 792 822
= 762 13
refl 202
law 825
subst 824 201 621 681 826
subst 763 811 777 823 827
subst 763 777 778 810 828
subst 772 135 5 775 829
subst 763 109 17 771 830
mp 203 761 831
intro 832
mp 158 215 833
intro 834
gen 835
mp 138 760 836
intro 837
dne 838
mp 206 215 839
intro 840
= 17 5
= 86 1
= 86 87
= 1 5
refl 1
law 846
subst 845 1 0 215 847
= 1 665
+ 17 0
add0 17
law 851
refl 850
law 853
subst 849 850 17 852 854
subst 844 0 1 848 855
subst 843 25 5 215 856
mp 842 215 857
intro 858
dne 859
mp 206 215 860
intro 861
mp 134 841 862
intro 863
dne 864
mp 206 215 865
intro 866
gen 867
mp 81 215 868
intro 869
dne 870
intro 871
intro 872
gen 873
gen 874
mp 152 758 875
intro 876
= 135 0
imp 878 68
= 6 135
imp 880 68
all 881
imp 882 68
imp 879 883
imp 140 884
all 885
= 0 0
imp 887 68
= 0 135
imp 889 68
all 890
imp 891 68
imp 888 892
ind 140
mp 887 215 362
intro 895
dne 896
intro 897
mp 893 894 898
= 135 135
spec 881 1 215
refl 135
law 902
mp 900 901 903
intro 904
intro 905
intro 906
gen 907
mp 886 899 908
mp 141 877 909
intro 910
= 561 120
imp 912 68
all 913
imp 914 68
= 573 397
imp 916 68
all 917
imp 918 68
+ 467 479
+ 397 920
= 921 120
spec 917 920 215
+ 472 49
+ 418 924
* 1 86
= 925 926
+ 396 5
= 1 396
+ 417 17
= 1 930
refl 928
law 932
subst 931 928 101 215 933
refl 101
law 935
subst 929 101 928 934 936
* 930 5
+ 472 938
+ 418 939
* 930 1
= 940 941
= 1 786
refl 87
law 944
subst 943 87 17 215 945
subst 764 17 87 946 770
= 940 1
* 1 396
* 86 396
+ 467 950
+ 949 951
+ 49 952
* 928 87
* 930 786
= 1 955
= 955 1
+ 5 396
* 958 776
+ 17 417
+ 5 101
* 960 961
= 962 1
+ 49 467
+ 949 950
+ 964 965
* 5 17
+ 967 472
* 5 417
* 101 417
+ 969 970
+ 968 971
= 972 1
+ 467 965
+ 49 974
+ 472 971
+ 967 976
+ 967 1
= 977 978
+ 969 1
+ 472 980
+ 969 473
= 981 982
+ 950 8
+ 950 1
+ 5 985
= 984 986
all 987
spec 34 467 215
spec 988 949 989
spec 983 950 990
refl 975
law 992
subst 979 974 952 991 993
+ 968 1
+ 967 473
= 995 996
* 17 86
+ 998 5
+ 999 1
+ 998 8
= 1000 1001
all 1002
spec 23 49 215
spec 1003 467 1004
spec 997 965 1005
subst 973 975 953 994 1006
* 5 776
* 396 776
+ 1008 1009
* 17 961
* 417 961
+ 1011 1012
= 1013 1
+ 964 1009
+ 968 1012
= 1016 995
= 1012 1
* 396 1
+ 1019 397
* 417 5
+ 1021 418
= 1022 1
+ 949 397
+ 969 418
= 1025 980
* 417 1
* 1 417
= 1027 1028
spec 51 396 215
spec 1029 86 1030
refl 1024
law 1032
subst 1026 397 950 1031 1033
+ 1 418
= 1022 1035
spec 1029 1 1030
refl 1020
law 1038
subst 1036 1019 949 1037 1039
subst 1023 1024 965 1034 1040
* 417 8
+ 1021 1027
= 1042 1043
* 588 8
* 588 5
* 588 1
+ 1046 1047
= 1045 1048
all 1049
spec 59 396 215
spec 1050 1 1051
spec 1044 86 1052
subst 1018 1020 965 1041 1053
refl 1015
law 1055
subst 1017 1009 965 1054 1056
+ 1 1012
= 1013 1058
= 1011 1
+ 44 467
+ 54 472
= 1062 474
= 55 654
spec 51 5 215
spec 1064 1 1065
refl 1061
law 1067
subst 1063 44 49 1066 1068
* 86 8
* 86 1
+ 122 1071
= 1070 1072
all 1073
spec 59 5 215
spec 1074 1 1075
spec 57 86 1076
subst 1060 1061 964 1069 1077
refl 1010
law 1079
subst 1059 1008 964 1078 1080
subst 1014 1015 966 1057 1081
* 960 1
+ 55 1027
= 1083 1084
* 109 1
+ 1071 44
= 1086 1087
all 1088
spec 65 5 215
spec 1089 396 1090
spec 1085 776 1091
subst 963 1010 966 1082 1092
subst 963 966 953 1007 1093
* 958 87
* 960 786
= 1096 1083
refl 1095
law 1098
subst 1097 87 776 789 1099
* 1 786
= 955 1101
+ 417 1
+ 1 417
= 1103 1104
spec 15 396 215
spec 1105 5 1106
refl 954
law 1108
subst 1102 928 958 1107 1109
subst 957 1095 959 1100 1110
subst 957 959 953 1094 1111
subst 956 954 953 1112 1109
+ 949 467
+ 49 1114
+ 950 1115
+ 969 472
+ 967 1117
+ 970 1118
= 1119 1
+ 950 1114
+ 49 1121
+ 970 1117
+ 967 1123
= 1124 978
= 1123 1
+ 950 467
+ 949 1127
+ 970 472
+ 969 1129
= 1130 980
+ 970 1
+ 1 970
= 1132 1133
spec 15 950 215
spec 1134 467 1135
refl 1128
law 1137
subst 1131 1127 951 1136 1138
+ 970 980
+ 969 1132
= 1140 1141
* 396 588
+ 1143 8
+ 1143 1
+ 5 1145
= 1144 1146
all 1147
spec 34 950 215
spec 1148 949 1149
spec 1142 467 1150
subst 1126 1128 952 1139 1151
refl 1122
law 1153
subst 1125 1121 952 1152 1154
+ 970 978
+ 967 1132
= 1156 1157
spec 1148 49 1149
spec 1158 1114 1159
subst 1120 1122 953 1155 1160
* 928 1
+ 467 1162
+ 950 1163
+ 970 939
= 1165 1132
= 939 1
+ 49 949
+ 467 1168
+ 967 969
+ 472 1170
= 1171 1
+ 467 949
+ 49 1173
+ 472 969
+ 967 1175
= 1176 978
spec 475 949 476
refl 1174
law 1179
subst 1177 1173 1114 1178 1180
+ 472 978
= 1182 996
spec 988 49 989
spec 1183 949 1184
subst 1172 1174 1115 1181 1185
= 939 473
= 938 1
* 958 1
* 960 5
= 1190 1
+ 44 1019
+ 54 1021
= 1193 1
+ 49 1019
+ 967 1021
= 1196 978
refl 1195
law 1198
subst 1197 1019 949 1037 1199
+ 1 1021
= 1193 1201
refl 1192
law 1203
subst 1202 44 49 1066 1204
subst 1194 1195 1168 1200 1205
spec 1085 1 1091
subst 1191 1192 1168 1206 1207
= 938 49
refl 1162
law 1210
subst 1209 928 958 1107 1211
subst 1188 1189 1168 1208 1212
refl 1163
law 1214
subst 1187 1162 1168 1213 1215
subst 1167 1169 1115 1186 1216
refl 1164
law 1218
subst 1166 1163 1115 1217 1219
+ 1 939
= 940 1221
+ 397 1163
refl 1223
law 1224
subst 1222 397 950 1031 1225
subst 948 1164 1116 1220 1226
subst 948 1116 953 1161 1227
subst 948 953 954 1113 1228
subst 942 87 17 947 1229
subst 927 928 101 937 1230
mp 922 923 1231
intro 1232
mp 919 215 1233
intro 1234
gen 1235
mp 90 215 1236
intro 1237
dne 1238
mp 915 215 1239
intro 1240
gen 1241
mp 105 215 1242
intro 1243
dne 1244
intro 1245
intro 1246
gen 1247
gen 1248
gen 1249
gen 1250
mp 132 911 1251
intro 1252
+ 396 86
+ 1254 1
= 1255 107
imp 1256 68
all 1257
imp 1258 68
+ 417 101
+ 1260 1
= 1261 1254
imp 1262 68
all 1263
imp 1264 68
+ 1254 8
= 1266 107
spec 1263 8 215
+ 1260 18
= 1269 776
+ 930 1
= 1269 1271
= 1269 1
+ 86 396
+ 5 1274
+ 1 1275
+ 928 87
+ 930 786
= 1 1278
= 1278 1
+ 958 776
+ 960 961
= 1282 1
+ 1 1274
+ 5 1284
+ 86 8
+ 5 87
= 1286 1287
all 1288
spec 34 5 215
spec 1289 1 1290
spec 32 1274 1291
+ 396 776
+ 5 1293
+ 417 961
+ 17 1295
= 1296 25
= 1295 1
+ 1 1254
+ 5 1260
= 1300 8
spec 1105 86 1106
refl 1299
law 1303
subst 1301 1254 1274 1302 1304
+ 417 8
+ 5 1103
= 1306 1307
+ 588 8
+ 588 1
+ 5 1310
= 1309 1311
all 1312
spec 34 396 215
spec 1313 1 1314
spec 1308 86 1315
subst 1298 1299 1284 1305 1316
refl 1294
law 1318
subst 1297 1293 1284 1317 1319
+ 960 1
+ 17 1103
= 1321 1322
+ 109 1
= 1324 1286
all 1325
spec 23 5 215
spec 1326 396 1327
spec 1323 776 1328
subst 1283 1294 1285 1320 1329
subst 1283 1285 1276 1292 1330
+ 958 87
+ 960 786
= 1333 1321
refl 1332
law 1335
subst 1334 87 776 789 1336
+ 1 786
= 1278 1338
refl 1277
law 1340
subst 1339 928 958 1107 1341
subst 1280 1332 1281 1337 1342
subst 1280 1281 1276 1331 1343
subst 1279 1277 1276 1344 1341
+ 1274 13
+ 101 417
+ 5 17
+ 1347 1348
= 1349 1
+ 1 958
+ 86 1351
+ 5 960
+ 101 1353
= 1354 1
+ 86 958
+ 1 1356
+ 101 960
+ 5 1358
= 1359 8
+ 101 25
+ 17 102
= 1361 1362
spec 800 5 801
spec 1363 396 1364
refl 1357
law 1366
subst 1360 1356 1275 1365 1367
+ 101 8
+ 5 102
= 1369 1370
spec 800 1 801
spec 1371 958 1372
subst 1355 1357 1276 1368 1373
+ 396 13
+ 86 1375
+ 417 1348
+ 101 1377
= 1378 102
= 1377 1
+ 1 928
+ 5 930
= 1382 8
refl 1381
law 1384
subst 1383 928 958 1107 1385
spec 1308 5 1315
subst 1380 1381 1351 1386 1387
refl 1376
law 1389
subst 1379 1375 1351 1388 1390
+ 1347 1
+ 101 1103
= 1392 1393
+ 928 1
= 1395 796
all 1396
spec 23 86 215
spec 1397 396 1398
spec 1394 13 1399
subst 1350 1376 1352 1391 1400
subst 1350 1352 1276 1374 1401
+ 1274 8
+ 1347 18
= 1404 1392
= 25 689
spec 15 5 215
spec 1406 1 1407
refl 1403
law 1409
subst 1405 8 13 1408 1410
+ 1 18
= 1269 1412
refl 1266
law 1414
subst 1413 1254 1274 1302 1415
subst 1273 1403 1346 1411 1416
subst 1273 1346 1276 1402 1417
subst 1273 1276 1277 1345 1418
subst 1272 87 17 947 1419
subst 1270 928 101 937 1420
mp 1267 1268 1421
intro 1422
mp 1265 215 1423
intro 1424
gen 1425
mp 90 215 1426
intro 1427
dne 1428
mp 1259 215 1429
intro 1430
gen 1431
mp 105 215 1432
intro 1433
dne 1434
intro 1435
intro 1436
gen 1437
gen 1438
gen 1439
gen 1440
mp 119 1253 1441
intro 1442
= 102 17
imp 1444 68
all 1445
imp 1446 68
= 797 86
imp 1448 68
all 1449
imp 1450 68
= 1369 17
spec 1449 8 215
+ 396 18
= 1454 1
= 1454 13
= 1 101
+ 396 17
= 1 1458
refl 786
law 1460
subst 1459 786 86 215 1461
refl 86
law 1463
subst 1457 86 786 1462 1464
+ 1 961
+ 786 1
+ 1458 5
= 1 1468
= 1468 1
+ 961 1
+ 17 396
+ 1472 5
= 1473 1
+ 5 658
spec 32 101 1291
+ 17 928
= 1477 25
+ 1 396
= 797 1479
spec 15 101 215
spec 1480 1 1481
refl 1370
law 1483
subst 1478 102 658 1482 1484
+ 1472 1
+ 17 797
= 1486 1487
spec 1326 101 1327
spec 1488 1 1489
subst 1474 1370 1475 1485 1490
subst 1474 1475 1466 1476 1491
= 1468 13
spec 1480 5 1481
refl 1467
law 1495
subst 1493 786 961 1494 1496
subst 1470 1471 1466 1492 1497
subst 1469 1467 1466 1498 1496
+ 101 13
+ 396 1348
= 1501 1
+ 5 1458
= 1503 8
refl 1338
law 1505
subst 1504 786 961 1494 1506
all 1308
spec 34 101 215
spec 1508 1 1509
spec 799 5 1510
subst 1502 1338 1466 1507 1511
= 1454 797
refl 1369
law 1514
subst 1513 8 13 1408 1515
subst 1455 1500 1466 1512 1516
subst 1455 1466 1467 1499 1517
subst 1456 786 86 1465 1518
subst 1455 87 17 947 1519
mp 1452 1453 1520
intro 1521
mp 1451 215 1522
intro 1523
gen 1524
mp 90 215 1525
intro 1526
dne 1527
mp 1447 215 1528
intro 1529
gen 1530
mp 90 215 1531
intro 1532
dne 1533
intro 1534
intro 1535
gen 1536
gen 1537
gen 1538
mp 100 1443 1539
intro 1540
= 234 1
spec 80 0 215
= 850 1
add0 5
law 1545
subst 1544 5 1 215 1546
mp 1542 1543 1547
intro 1548
intro 1549
gen 1550
gen 1551
mp 85 1541 1552
intro 1553
spec 74 1 215
spec 3 1 215
mp 3 1555 1556
intro 1557
gen 1558
mp 77 1554 1559
intro 1560
= 232 1
spec 69 0 215
mp 1562 1563 238
intro 1564
gen 1565
mp 72 1561 1566
intro 1567
+ 86 17
* 1569 5
= 1570 1
* 1 18
* 5 1569
= 1573 1
+ 654 49
+ 467 967
= 1576 1
+ 55 49
+ 122 967
+ 122 1
= 1579 1580
spec 51 1 215
spec 50 5 1582
refl 1578
law 1584
subst 1581 49 44 1583 1585
+ 1 967
= 1576 1587
spec 50 17 1582
refl 1575
law 1590
subst 1588 654 55 1589 1591
subst 1577 1578 62 1586 1592
* 5 87
+ 467 44
= 1594 1595
spec 59 1 215
spec 58 17 1597
spec 1596 5 1598
subst 1574 1575 62 1593 1599
* 1569 1
* 1 1569
= 1601 1602
spec 51 18 215
spec 1603 1 1604
subst 1571 1572 62 1600 1605
gen 1606
gen 1607
gen 1608
mp 66 1568 1609
intro 1610
+ 5 135
* 17 1612
* 17 135
+ 54 1614
= 1613 1615
imp 57 1616
all 1617
* 5 232
* 5 0
+ 44 1620
= 1619 1621
ind 57
* 17 234
= 1624 1
+ 44 0
+ 54 0
= 1627 260
* 17 0
= 1 1629
mul0 5
law 1631
refl 1620
law 1633
subst 1630 1620 0 1632 1634
refl 1626
law 1636
subst 1628 0 1620 1635 1637
= 1 1627
add0 44
law 1640
subst 1639 1626 44 1641 1637
subst 372 1626 1621 1638 1642
= 1624 55
refl 1619
law 1645
subst 1644 232 1 238 1646
subst 1625 44 1621 1643 1647
mp 1622 1623 1648
+ 17 6
* 86 1650
= 1651 1
* 17 9
s 18
* 86 1654
= 1655 1
+ 53 17
* 86 18
+ 1658 86
= 1659 1
+ 56 17
+ 265 122
+ 1662 86
= 1663 1
+ 55 17
+ 54 1665
+ 122 86
+ 265 1667
= 1668 270
* 86 6
= 1 1670
mulS 17 1
law 1672
refl 1614
law 1674
subst 1671 1614 1665 1673 1675
refl 1666
law 1677
subst 1669 1665 1614 1676 1678
+ 1662 1
+ 265 1580
= 1680 1681
* 101 86
+ 1683 5
+ 1684 1
+ 1683 8
= 1685 1686
all 1687
spec 23 54 215
spec 1688 55 1689
spec 1682 17 1690
subst 1664 1666 1615 1679 1691
= 1659 776
refl 1657
law 1694
subst 1693 53 56 215 1695
subst 1660 1661 1615 1692 1696
mulS 17 8
law 1698
subst 1656 1657 1615 1697 1699
= 1651 1071
addS 5 1
law 1702
refl 1613
law 1704
subst 1701 1612 9 1703 1705
subst 1652 1653 1615 1700 1706
intro 1707
gen 1708
mp 1618 1649 1709
gen 1710
gen 1711
mp 60 1611 1712
intro 1713
* 5 135
* 135 5
= 1715 1716
imp 50 1717
all 1718
* 1 0
= 1720 36
ind 50
= 1620 1
* 0 5
= 1 1724
spec 37 1 215
refl 36
law 1727
subst 1725 36 0 1726 1728
mul0 1
law 1730
subst 1723 0 36 1729 1731
mp 1721 1722 1732
* 17 6
= 1734 1
+ 44 5
+ 54 17
= 1737 1
+ 49 5
* 6 17
= 1 1740
spec 47 1 215
spec 46 5 1742
refl 1716
law 1744
subst 1741 1716 1739 1743 1745
= 1737 689
refl 1736
law 1748
subst 1747 44 49 215 1749
subst 1738 1739 1716 1746 1750
mulS 5 1
law 1752
subst 1735 1736 1716 1751 1753
intro 1754
gen 1755
mp 1719 1733 1756
gen 1757
mp 52 1714 1758
intro 1759
* 6 135
+ 1715 135
= 1761 1762
imp 46 1763
all 1764
* 135 0
+ 1720 0
= 1766 1767
ind 46
* 6 0
= 1770 1
+ 1620 0
= 1 1772
add0 1720
law 1774
refl 1767
law 1776
subst 1773 1767 1720 1775 1777
= 1 1620
refl 1720
law 1780
subst 1779 1720 0 1731 1781
subst 353 1720 1767 1778 1782
mul0 135
law 1784
subst 1771 0 1767 1783 1785
mp 1768 1769 1786
* 143 6
= 1788 1
+ 43 6
* 143 5
+ 1791 143
= 1792 1
+ 45 6
+ 54 5
+ 1795 143
= 1796 1
+ 45 5
s 1798
+ 1795 17
s 1800
= 1801 1
+ 1736 1
s 1803
+ 1737 5
s 1805
= 1806 1
+ 1736 135
+ 1737 6
+ 1 6
= 1809 1810
= 1 1734
refl 1715
law 1813
subst 1812 1715 1736 1753 1814
refl 1808
law 1816
subst 1811 1736 1715 1815 1817
= 1 1809
addS 1736 1
law 1820
subst 1819 1808 1804 1821 1817
subst 1807 1808 1762 1818 1822
= 1801 135
+ 1795 1
+ 260 5
= 1825 1826
+ 265 5
+ 1828 1
+ 270 5
= 1829 1830
all 1831
spec 29 44 215
spec 1832 1 1833
spec 1827 5 1834
refl 1799
law 1836
subst 1824 1798 1803 1835 1837
subst 1802 1804 1762 1823 1838
addS 45 5
law 1840
subst 1797 1799 1762 1839 1841
+ 1 143
= 1792 1843
refl 1790
law 1845
subst 1844 43 45 215 1846
subst 1793 1794 1762 1842 1847
mulS 6 1
law 1849
subst 1789 1790 1762 1848 1850
intro 1851
gen 1852
mp 1765 1787 1853
gen 1854
mp 48 1760 1855
intro 1856
* 39 135
= 1858 135
imp 41 1859
all 1860
* 39 0
= 1862 0
ind 41
mul0 39
law 1865
mp 1863 1864 1866
* 39 6
= 1868 1
+ 40 39
+ 177 39
= 1871 1
+ 40 0
s 1873
+ 177 0
s 1875
= 1876 1
subst 248 40 1 215 251
= 1876 135
add0 40
law 1880
refl 1874
law 1882
subst 1879 1873 40 1881 1883
subst 1877 214 135 1878 1884
addS 40 0
law 1886
subst 1872 1874 135 1885 1887
mulS 39 1
law 1889
subst 1869 1870 135 1888 1890
intro 1891
gen 1892
mp 1861 1867 1893
mp 42 1857 1894
intro 1895
* 0 135
= 1897 0
imp 37 1898
all 1899
* 0 0
= 1901 0
ind 37
mul0 0
law 1904
mp 1902 1903 1905
* 0 6
= 1907 1
+ 36 0
+ 1724 0
= 1910 1
add0 36
law 1912
subst 1911 36 0 215 1913
mulS 0 1
law 1915
subst 1908 1909 0 1914 1916
intro 1917
gen 1918
mp 1900 1906 1919
mp 38 1896 1920
intro 1921
+ 86 18
= 1923 1
+ 1569 5
= 1925 1
+ 1348 1
+ 17 86
+ 1928 1
+ 17 87
= 1929 1930
spec 1326 17 1327
spec 1931 1 1932
= 1925 13
= 87 776
spec 15 17 215
spec 1935 5 1936
refl 19
law 1938
subst 1934 18 1348 1937 1939
subst 1926 1927 31 1933 1940
= 1 1925
+ 1569 1
+ 86 25
= 1943 1944
= 1467 1369
all 1946
spec 23 17 215
spec 1947 5 1948
spec 1945 1 1949
subst 1942 19 20 1950 1939
subst 1924 19 31 1941 1951
gen 1952
gen 1953
gen 1954
mp 35 1922 1955
intro 1956
+ 17 13
+ 109 17
= 1 1959
spec 1947 1 1948
spec 1325 5 1961
refl 26
law 1963
subst 1960 26 1958 1962 1964
= 1923 87
refl 20
law 1967
subst 1966 8 13 1408 1968
subst 1924 1958 26 1965 1969
subst 1926 20 26 1970 1950
gen 1971
gen 1972
gen 1973
mp 30 1957 1974
intro 1975
+ 18 135
+ 17 1612
= 1977 1978
imp 21 1979
all 1980
+ 8 0
+ 5 232
= 1982 1983
ind 21
+ 18 0
= 1986 1
= 18 25
= 1 234
refl 232
law 1990
subst 1989 232 1 238 1991
refl 8
law 1993
subst 1988 1 232 1992 1994
add0 8
law 1996
subst 1987 8 1983 1995 1997
mp 1984 1985 1998
+ 1569 6
= 2000 1
s 19
s 1925
= 2003 1
s 20
s 1923
= 2006 1
+ 17 9
+ 86 1654
= 2009 87
= 1 1650
refl 1612
law 2012
subst 2011 1612 9 1703 2013
refl 2008
law 2015
subst 2010 9 1612 2014 2016
= 1 2009
addS 17 8
law 2019
subst 2018 2008 2005 2020 2016
subst 2007 2008 1978 2017 2021
= 2003 135
refl 2002
law 2024
subst 2023 19 20 215 2025
subst 2004 2005 1978 2022 2026
addS 18 1
law 2028
subst 2001 2002 1978 2027 2029
intro 2030
gen 2031
mp 1981 1999 2032
gen 2033
gen 2034
mp 24 1976 2035
intro 2036
+ 135 5
= 1612 2038
imp 14 2039
all 2040
= 232 2
ind 14
+ 0 5
= 1 2044
refl 2
law 2046
subst 2045 2 1 1556 2047
subst 1542 1 2 2048 238
mp 2042 2043 2049
= 1650 1
= 1654 1
s 13
+ 6 17
= 1 2054
spec 11 1 215
spec 10 5 2056
refl 2038
law 2058
subst 2055 2038 2053 2057 2059
= 1654 135
refl 9
law 2062
subst 2061 8 13 215 2063
subst 2052 2053 2038 2060 2064
subst 2051 9 2038 2065 1703
intro 2066
gen 2067
mp 2041 2050 2068
gen 2069
mp 16 2037 2070
intro 2071
+ 6 135
s 1612
= 2073 2074
imp 10 2075
all 2076
+ 135 0
= 2078 233
ind 10
+ 6 0
= 2081 1
subst 880 1 232 1992 903
add0 135
law 2084
subst 2082 135 233 2083 2085
mp 2079 2080 2086
+ 143 6
= 2088 1
s 7
+ 143 5
s 2091
= 2092 1
s 9
s 1654
= 2095 135
refl 2094
law 2097
subst 2096 9 1612 2014 2098
= 2092 135
refl 2090
law 2101
subst 2100 7 9 215 2102
subst 2093 2094 2074 2099 2103
addS 6 1
law 2105
subst 2089 2090 2074 2104 2106
intro 2107
gen 2108
mp 2077 2087 2109
gen 2110
mp 12 2072 2111
intro 2112
+ 0 135
= 2114 135
imp 3 2115
all 2116
+ 0 0
= 2118 0
ind 3
add0 0
law 2121
mp 2119 2120 2122
+ 0 6
= 2124 1
s 2
s 2044
= 2127 135
refl 2126
law 2129
subst 2128 2 1 215 2130
addS 0 1
law 2132
subst 2125 2126 135 2131 2133
intro 2134
gen 2135
mp 2117 2123 2136
mp 4 2113 2137"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 * n1)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n1 = 0) → False) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 * n1))))))) :=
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
