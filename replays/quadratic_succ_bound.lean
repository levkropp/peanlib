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
v n1
s 3
* 4 4
* 2 5
+ 6 1
v n0
+ 7 8
* 3 3
* 2 10
+ 11 1
s 2
s 13
* 12 14
= 9 15
bot
imp 16 17
all 18
imp 19 17
all 20"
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
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
= 8 5
bot
imp 70 71
all 72
imp 73 71
all 74
= 2 5
imp 76 71
all 77
imp 78 71
all 79
= 5 1
= 25 5
imp 82 71
all 83
imp 84 71
imp 81 85
all 86
all 87
v n3
+ 89 1
= 90 17
imp 91 71
all 92
imp 93 71
= 90 5
imp 95 71
all 96
imp 97 71
imp 85 98
imp 94 99
all 100
all 101
all 102
v n4
+ 104 1
= 105 89
imp 106 71
all 107
imp 108 71
+ 104 17
+ 110 1
+ 89 5
= 111 112
imp 113 71
all 114
imp 115 71
imp 85 116
imp 109 117
all 118
all 119
all 120
all 121
* 104 17
+ 123 1
* 89 5
= 124 125
imp 126 71
all 127
imp 128 71
imp 85 129
imp 109 130
all 131
all 132
all 133
all 134
= 1 0
imp 136 71
s 1
= 5 138
imp 139 71
all 140
imp 141 71
imp 137 142
all 143
imp 81 71
s 17
+ 146 1
= 147 5
imp 148 71
all 149
imp 150 71
imp 145 151
imp 85 152
all 153
all 154
* 5 5
= 8 156
imp 157 71
all 158
imp 159 71
all 160
s 39
* 162 156
s 162
+ 163 164
s 164
* 166 5
+ 165 167
+ 168 1
+ 163 39
* 170 166
= 169 171
imp 172 71
all 173
imp 174 71
* 6 6
* 162 176
+ 177 39
+ 178 1
= 179 168
imp 180 71
all 181
imp 182 71
* 146 146
* 162 184
+ 185 39
+ 186 1
* 17 17
* 162 188
+ 189 164
* 166 17
+ 190 191
= 187 192
imp 193 71
all 194
imp 195 71
+ 192 1
= 197 5
imp 198 71
all 199
imp 200 71
= 187 5
imp 202 71
all 203
imp 204 71
imp 201 205
imp 196 206
* 1 1
* 162 208
+ 209 39
* 210 166
s 89
* 212 212
* 162 213
+ 214 39
+ 215 1
= 216 17
imp 217 71
all 218
imp 219 71
= 216 5
imp 221 71
all 222
imp 223 71
imp 85 224
imp 220 225
all 226
+ 209 164
* 166 1
+ 228 229
* 138 138
* 162 231
+ 232 39
hyp
spec 102 233 234
spec 227 230 235
spec 207 211 236
= 233 230
= 178 1
imp 239 205
spec 87 233 234
spec 240 230 241
+ 208 208
+ 1 243
+ 1 244
+ 1 245
+ 1 246
+ 39 247
+ 39 248
+ 39 249
= 1 168
= 168 1
+ 39 243
+ 39 253
+ 39 254
+ 1 1
+ 1 256
+ 1 257
+ 255 258
+ 156 156
+ 39 260
+ 39 261
+ 39 262
+ 5 5
+ 5 264
+ 5 265
+ 263 266
= 267 1
+ 254 258
+ 39 269
+ 262 266
+ 39 271
+ 39 1
= 272 273
= 271 1
+ 253 258
+ 39 276
+ 261 266
+ 39 278
= 279 273
= 278 1
+ 243 258
+ 39 282
+ 260 266
+ 39 284
= 285 273
= 284 1
+ 1 208
+ 1 288
+ 1 289
+ 1 290
+ 208 291
+ 5 156
+ 5 293
+ 5 294
+ 5 295
+ 156 296
= 297 1
+ 208 290
+ 1 299
+ 156 295
+ 5 301
= 302 8
= 301 1
+ 208 289
+ 1 305
+ 156 294
+ 5 307
= 308 8
= 307 1
+ 208 288
+ 1 311
+ 156 293
+ 5 313
= 314 8
+ 156 8
+ 156 1
+ 5 317
= 316 318
+ 188 8
+ 188 1
+ 5 321
= 320 322
all 323
spec 34 208 234
spec 324 1 325
spec 319 208 326
refl 312
law 328
subst 315 311 244 327 329
spec 319 288 326
subst 310 312 245 330 331
refl 306
law 333
subst 309 305 245 332 334
spec 319 289 326
subst 304 306 246 335 336
refl 300
law 338
subst 303 299 246 337 339
spec 319 290 326
subst 298 300 247 340 341
+ 208 258
+ 208 343
+ 156 266
+ 156 345
= 346 317
= 345 1
+ 208 257
+ 1 349
+ 156 265
+ 5 351
= 352 8
= 351 1
+ 208 256
+ 1 355
+ 156 264
+ 5 357
= 358 8
= 357 1
+ 208 1
+ 1 361
+ 156 5
+ 5 363
= 364 8
+ 1 156
= 317 366
spec 15 208 234
spec 367 1 368
refl 362
law 370
subst 365 361 288 369 371
spec 319 1 326
subst 360 362 289 372 373
refl 356
law 375
subst 359 355 289 374 376
spec 319 256 326
subst 354 356 290 377 378
refl 350
law 380
subst 353 349 290 379 381
spec 319 257 326
subst 348 350 291 382 383
refl 344
law 385
subst 347 343 291 384 386
+ 260 1
+ 156 317
= 388 389
+ 188 5
+ 391 1
= 392 320
all 393
spec 23 208 234
spec 394 208 395
spec 390 258 396
subst 287 344 292 387 397
subst 287 292 247 342 398
refl 283
law 400
subst 286 282 247 399 401
+ 261 1
+ 39 388
= 403 404
+ 39 5
+ 406 1
+ 39 8
= 407 408
all 409
spec 23 39 234
spec 410 243 411
spec 405 258 412
subst 281 283 248 402 413
refl 277
law 415
subst 280 276 248 414 416
+ 262 1
+ 39 403
= 418 419
spec 410 253 411
spec 420 258 421
subst 275 277 249 417 422
refl 270
law 424
subst 274 269 249 423 425
+ 263 1
+ 39 418
= 427 428
spec 410 254 411
spec 429 258 430
subst 268 270 250 426 431
+ 255 229
+ 263 167
= 434 427
= 167 1
+ 39 39
+ 39 437
+ 39 438
* 439 1
* 439 5
= 441 1
* 438 1
+ 43 443
* 39 5
* 438 5
+ 445 446
= 447 1
+ 1 443
+ 5 446
= 450 8
= 446 1
* 437 1
+ 43 453
* 437 5
+ 445 455
= 456 1
+ 1 453
+ 5 455
= 459 8
= 455 1
+ 43 43
+ 445 445
= 463 1
+ 1 43
+ 5 445
= 466 8
spec 44 1 234
refl 465
law 469
subst 467 43 1 468 470
+ 1 445
= 463 472
refl 462
law 474
subst 473 43 1 468 475
subst 464 465 256 471 476
= 453 462
* 406 1
+ 43 47
= 479 480
all 481
spec 68 39 234
spec 482 39 483
spec 478 1 484
subst 461 462 256 477 485
refl 458
law 487
subst 460 453 256 486 488
+ 1 455
= 456 490
refl 454
law 492
subst 491 43 1 468 493
subst 457 458 257 489 494
= 443 454
spec 482 437 483
spec 496 1 497
subst 452 454 257 495 498
refl 449
law 500
subst 451 443 257 499 501
+ 1 446
= 447 503
refl 444
law 505
subst 504 43 1 468 506
subst 448 449 258 502 507
= 440 444
spec 482 438 483
spec 509 1 510
subst 442 444 258 508 511
= 167 52
= 166 1
+ 438 39
= 515 1
+ 437 39
+ 39 517
= 518 273
+ 437 1
+ 39 273
= 520 521
spec 410 39 411
spec 522 39 523
refl 518
law 525
subst 519 517 438 524 526
+ 438 1
+ 39 520
= 528 529
spec 410 437 411
spec 530 39 531
subst 516 518 439 527 532
s 438
= 1 515
+ 438 0
s 536
= 537 138
add0 438
law 539
refl 537
law 541
subst 538 536 438 540 542
addS 438 0
law 544
subst 516 537 534 543 545
refl 515
law 547
subst 535 515 534 546 548
= 166 138
= 164 1
s 437
= 1 517
= 517 1
+ 437 0
s 555
= 556 138
add0 437
law 558
refl 556
law 560
subst 557 555 437 559 561
addS 437 0
law 563
subst 554 556 552 562 564
refl 517
law 566
subst 553 517 552 565 567
= 164 138
= 1 437
= 437 1
+ 39 0
s 572
= 573 138
add0 39
law 575
refl 573
law 577
subst 574 572 39 576 578
addS 39 0
law 580
subst 571 573 162 579 581
refl 437
law 583
subst 570 437 162 582 584
refl 164
law 586
subst 569 162 437 585 587
subst 551 552 517 568 588
subst 551 517 438 524 589
refl 166
law 591
subst 550 164 438 590 592
subst 514 534 515 549 593
subst 514 515 439 533 594
refl 229
law 596
subst 513 166 439 595 597
subst 436 440 258 512 598
refl 433
law 600
subst 435 229 258 599 601
+ 1 167
= 168 603
= 165 1
+ 243 438
+ 260 438
= 607 1
+ 39 208
+ 39 609
+ 39 610
+ 208 611
+ 39 156
+ 39 613
+ 39 614
+ 156 615
= 616 1
+ 208 610
+ 39 618
+ 156 614
+ 39 620
= 621 273
= 620 1
+ 208 609
+ 39 624
+ 156 613
+ 39 626
= 627 273
+ 156 273
+ 39 317
= 629 630
spec 324 39 325
spec 631 208 632
refl 625
law 634
subst 628 624 253 633 635
spec 631 609 632
subst 623 625 254 636 637
refl 619
law 639
subst 622 618 254 638 640
spec 631 610 632
subst 617 619 255 641 642
+ 208 438
+ 208 644
+ 156 438
+ 156 646
= 647 317
= 646 1
+ 208 437
+ 39 650
+ 156 437
+ 39 652
= 653 273
= 652 1
+ 208 39
+ 39 656
+ 156 39
+ 39 658
= 659 273
spec 367 39 368
refl 657
law 662
subst 660 656 609 661 663
spec 631 39 632
subst 655 657 610 664 665
refl 651
law 667
subst 654 650 610 666 668
spec 631 437 632
subst 649 651 611 669 670
refl 645
law 672
subst 648 644 611 671 673
spec 390 438 396
subst 608 645 612 674 675
subst 608 612 255 643 676
+ 243 164
+ 260 164
= 679 388
refl 678
law 681
subst 680 164 438 590 682
+ 1 164
= 165 684
= 163 1
* 437 208
* 437 156
= 688 1
* 39 208
+ 690 690
* 39 156
+ 692 692
= 693 1
+ 208 690
+ 156 692
= 696 317
spec 44 208 234
refl 695
law 699
subst 697 690 208 698 700
+ 1 692
= 693 702
refl 691
law 704
subst 703 690 208 698 705
subst 694 695 243 701 706
spec 478 208 484
subst 689 691 243 707 708
* 1 156
= 163 710
refl 209
law 712
subst 711 162 437 585 713
subst 686 687 243 709 714
refl 228
law 716
subst 685 209 243 715 717
subst 605 678 606 683 718
subst 605 606 255 677 719
refl 230
law 721
subst 604 228 255 720 722
subst 252 433 259 602 723
subst 252 259 250 432 724
subst 251 230 250 725 722
+ 249 39
+ 5 260
+ 5 728
+ 5 729
+ 5 730
+ 39 731
+ 39 732
+ 733 39
= 734 1
+ 248 39
+ 39 736
+ 732 39
+ 39 738
= 739 273
= 738 1
+ 247 39
+ 39 742
+ 731 39
+ 39 744
= 745 273
= 744 1
+ 39 246
+ 1 748
+ 5 273
= 750 408
spec 34 1 234
spec 33 39 752
spec 751 246 753
+ 246 39
+ 1 755
+ 730 39
+ 5 757
= 758 8
= 757 1
+ 39 245
+ 1 761
spec 751 245 753
+ 245 39
+ 1 764
+ 729 39
+ 5 766
= 767 8
= 766 1
+ 39 244
+ 1 770
spec 751 244 753
+ 244 39
+ 1 773
+ 728 39
+ 5 775
= 776 8
= 775 1
+ 1 253
spec 751 243 753
+ 243 39
+ 1 781
+ 260 39
+ 5 783
= 784 8
= 783 1
+ 208 656
+ 156 658
= 788 317
refl 787
law 790
subst 789 656 609 661 791
spec 390 39 396
subst 786 787 624 792 793
subst 786 624 253 633 794
refl 782
law 796
subst 785 781 253 795 797
+ 728 1
+ 5 388
= 799 800
spec 23 1 234
spec 22 243 802
spec 801 39 803
subst 778 782 779 798 804
subst 778 779 770 780 805
refl 774
law 807
subst 777 773 770 806 808
+ 729 1
+ 5 799
= 810 811
spec 22 244 802
spec 812 39 813
subst 769 774 771 809 814
subst 769 771 761 772 815
refl 765
law 817
subst 768 764 761 816 818
+ 730 1
+ 5 810
= 820 821
spec 22 245 802
spec 822 39 823
subst 760 765 762 819 824
subst 760 762 748 763 825
refl 756
law 827
subst 759 755 748 826 828
+ 731 1
+ 5 820
= 830 831
spec 22 246 802
spec 832 39 833
subst 747 756 749 829 834
subst 747 749 248 754 835
refl 743
law 837
subst 746 742 248 836 838
+ 732 1
+ 39 830
= 840 841
spec 410 247 411
spec 842 39 843
subst 741 743 249 839 844
refl 737
law 846
subst 740 736 249 845 847
+ 733 1
+ 39 840
= 849 850
spec 410 248 411
spec 851 39 852
subst 735 737 250 848 853
+ 1 39
= 178 855
= 177 1
+ 39 289
* 437 858
+ 39 294
* 437 860
= 861 1
+ 858 858
+ 860 860
= 864 1
+ 289 858
+ 39 866
+ 294 860
+ 39 868
= 869 273
= 868 1
+ 288 858
+ 1 872
+ 293 860
+ 5 874
= 875 8
= 874 1
+ 208 858
+ 1 878
+ 156 860
+ 5 880
= 881 8
= 880 1
+ 39 305
+ 39 307
= 885 273
refl 884
law 887
subst 886 305 245 332 888
spec 631 289 632
subst 883 884 761 889 890
refl 879
law 892
subst 882 878 761 891 893
+ 293 1
= 895 318
spec 22 208 802
spec 896 858 897
subst 877 879 762 894 898
subst 877 762 748 763 899
refl 873
law 901
subst 876 872 748 900 902
+ 294 1
+ 5 895
= 904 905
spec 22 288 802
spec 906 858 907
subst 871 873 749 903 908
subst 871 749 248 754 909
refl 867
law 911
subst 870 866 248 910 912
+ 860 1
+ 39 904
= 914 915
spec 410 289 411
spec 916 858 917
subst 865 867 249 913 918
* 39 858
+ 920 920
* 39 860
+ 922 922
= 923 1
+ 858 920
+ 860 922
= 926 914
= 922 1
* 39 39
* 39 289
+ 929 930
* 39 294
+ 929 932
= 933 1
+ 39 930
+ 39 932
= 936 273
= 932 1
* 39 288
+ 43 939
* 39 293
+ 445 941
= 942 1
+ 1 939
+ 5 941
= 945 8
= 941 1
+ 43 690
+ 445 692
= 949 1
+ 1 690
+ 5 692
= 952 8
refl 951
law 954
subst 953 690 208 698 955
= 949 702
refl 948
law 958
subst 957 43 1 468 959
subst 950 951 288 956 960
* 39 8
+ 445 43
= 962 963
all 964
spec 62 39 234
spec 965 1 966
spec 964 208 967
subst 947 948 288 961 968
refl 944
law 970
subst 946 939 288 969 971
+ 1 941
= 942 973
refl 940
law 975
subst 974 43 1 468 976
subst 943 944 289 972 977
spec 964 288 967
subst 938 940 289 978 979
refl 935
law 981
subst 937 930 289 980 982
+ 1 932
= 933 984
spec 44 39 234
refl 931
law 987
subst 985 929 39 986 988
subst 934 935 858 983 989
* 39 273
+ 929 43
= 991 992
spec 965 39 966
spec 993 289 994
subst 928 931 858 990 995
refl 925
law 997
subst 927 920 858 996 998
+ 1 922
= 923 1000
refl 921
law 1002
subst 1001 920 858 996 1003
subst 924 925 863 999 1004
spec 478 858 484
subst 862 921 863 1005 1006
subst 862 863 249 919 1007
* 437 231
* 437 176
= 1010 453
= 176 1
* 273 273
* 406 406
= 1014 1
+ 273 288
spec 410 1 411
spec 409 288 1017
* 1 273
+ 991 1019
* 39 406
* 5 406
+ 1021 1022
= 1023 1
+ 273 1019
+ 406 1022
= 1026 407
= 1022 1
+ 40 208
* 5 39
+ 1030 156
= 1031 366
spec 41 1 234
refl 1029
law 1034
subst 1032 40 1 1033 1035
* 5 273
+ 1030 47
= 1037 1038
spec 62 1 234
spec 61 39 1040
spec 1039 1 1041
subst 1028 1029 288 1036 1042
refl 1025
law 1044
subst 1027 1019 288 1043 1045
+ 1 1022
= 1023 1047
= 1021 1
+ 929 445
= 1050 1
+ 39 43
+ 39 445
= 1053 273
refl 1052
law 1055
subst 1054 43 1 468 1056
= 1050 472
refl 992
law 1059
subst 1058 929 39 986 1060
subst 1051 1052 273 1057 1061
spec 993 1 994
subst 1049 992 273 1062 1063
refl 1020
law 1065
subst 1048 991 273 1064 1066
subst 1024 1025 1016 1046 1067
spec 482 1 483
spec 481 273 1069
subst 1015 1020 1016 1068 1070
subst 1015 1016 858 1018 1071
* 273 138
* 406 6
= 1074 479
= 6 1
spec 15 1 234
spec 14 39 1077
+ 5 39
= 1 1079
= 1079 1
+ 1 0
s 1082
+ 5 0
s 1084
= 1085 138
add0 1
law 1087
refl 1083
law 1089
subst 1086 1082 1 1088 1090
addS 1 0
law 1092
subst 1081 1083 138 1091 1093
refl 855
law 1095
subst 1080 855 138 1094 1096
subst 1076 855 273 1078 1097
refl 1073
law 1099
subst 1075 138 273 1098 1100
* 1 6
= 176 1102
refl 231
law 1104
subst 1103 138 273 1098 1105
subst 1012 1073 1013 1101 1106
subst 1012 1013 858 1072 1107
refl 1009
law 1109
subst 1011 231 858 1108 1110
* 1 176
= 177 1112
refl 232
law 1114
subst 1113 162 437 585 1115
subst 857 1009 859 1111 1116
subst 857 859 249 1008 1117
refl 233
law 1119
subst 856 232 249 1118 1120
subst 239 727 250 854 1121
subst 239 250 230 726 1122
mp 238 242 1123
mp 183 237 1124
+ 163 166
s 166
s 1127
* 1128 156
+ 1126 1129
+ 1130 1
= 1131 171
imp 1132 71
all 1133
imp 1134 71
= 169 1130
imp 1136 71
all 1137
imp 1138 71
+ 189 166
* 1128 188
+ 1140 1141
= 197 1142
imp 1143 71
all 1144
imp 1145 71
+ 1142 1
= 1147 5
imp 1148 71
all 1149
imp 1150 71
imp 1151 201
imp 1146 1152
* 89 89
* 162 1154
+ 1155 164
* 166 89
+ 1156 1157
+ 1158 1
= 1159 17
imp 1160 71
all 1161
imp 1162 71
= 1159 5
imp 1164 71
all 1165
imp 1166 71
imp 85 1167
imp 1163 1168
all 1169
+ 209 166
* 1128 208
+ 1171 1172
spec 102 230 234
spec 1170 1173 1174
spec 1153 211 1175
+ 167 1
= 1177 1129
imp 1178 71
all 1179
imp 1180 71
+ 165 1
= 1182 1126
imp 1183 71
all 1184
imp 1185 71
+ 190 1
= 1187 1140
imp 1188 71
all 1189
imp 1190 71
+ 191 1
= 1192 5
imp 1193 71
all 1194
imp 1195 71
+ 1140 5
= 197 1197
imp 1198 71
all 1199
imp 1200 71
imp 1196 1201
imp 1191 1202
+ 1156 1
+ 1155 166
= 1204 1205
imp 1206 71
all 1207
imp 1208 71
+ 1156 17
+ 1210 1
+ 1205 5
= 1211 1212
imp 1213 71
all 1214
imp 1215 71
imp 85 1216
imp 1209 1217
all 1218
* 104 104
* 162 1220
+ 1221 164
+ 1222 1
= 1223 89
imp 1224 71
all 1225
imp 1226 71
+ 1222 17
+ 1228 1
= 1229 112
imp 1230 71
all 1231
imp 1232 71
imp 85 1233
imp 1227 1234
all 1235
all 1236
spec 121 228 234
spec 1237 1171 1238
spec 1219 229 1239
spec 1203 1172 1240
+ 228 39
= 1242 1171
spec 1184 39 234
+ 165 39
= 1245 1
+ 39 255
= 1 1126
= 1126 1
+ 243 439
+ 260 439
= 1251 1
+ 39 611
+ 208 1253
+ 39 615
+ 156 1255
= 1256 1
+ 39 612
+ 39 616
= 1259 273
refl 1258
law 1261
subst 1260 612 255 643 1262
spec 631 611 632
subst 1257 1258 1247 1263 1264
+ 208 439
+ 208 1266
+ 156 439
+ 156 1268
= 1269 317
= 1268 1
+ 39 644
+ 39 646
= 1273 273
refl 1272
law 1275
subst 1274 644 611 671 1276
spec 631 438 632
subst 1271 1272 1253 1277 1278
refl 1267
law 1280
subst 1270 1266 1253 1279 1281
spec 390 439 396
subst 1252 1267 1254 1282 1283
subst 1252 1254 1247 1265 1284
+ 243 166
+ 260 166
= 1287 388
refl 1286
law 1289
subst 1288 166 439 595 1290
+ 1 166
= 1126 1292
refl 1171
law 1294
subst 1293 209 243 715 1295
subst 1249 1286 1250 1291 1296
subst 1249 1250 1247 1285 1297
subst 1248 1171 1247 1298 1295
+ 255 39
+ 263 39
= 1301 1
+ 254 39
+ 39 1303
+ 262 39
+ 39 1305
= 1306 273
= 1305 1
+ 253 39
+ 39 1309
+ 261 39
+ 39 1311
= 1312 273
= 1311 1
+ 39 781
+ 39 783
= 1316 273
refl 1315
law 1318
subst 1317 781 253 795 1319
spec 405 39 412
subst 1314 1315 254 1320 1321
refl 1310
law 1323
subst 1313 1309 254 1322 1324
spec 420 39 421
subst 1308 1310 255 1325 1326
refl 1304
law 1328
subst 1307 1303 255 1327 1329
spec 429 39 430
subst 1302 1304 1247 1330 1331
= 1245 855
refl 1242
law 1334
subst 1333 228 255 720 1335
subst 1246 1300 1247 1332 1336
subst 1246 1247 1171 1299 1337
mp 1243 1244 1338
intro 1339
mp 1186 1241 1340
+ 166 1
= 1342 1128
imp 1343 71
all 1344
imp 1345 71
* 1128 5
= 1192 1347
imp 1348 71
all 1349
imp 1350 71
imp 85 1351
imp 1346 1352
all 1353
= 1342 89
imp 1355 71
all 1356
imp 1357 71
= 1192 125
imp 1359 71
all 1360
imp 1361 71
imp 85 1362
imp 1358 1363
all 1364
all 1365
spec 134 166 234
spec 1366 1128 1367
spec 1354 1 1368
spec 1353 208 1369
+ 166 162
= 1371 1128
spec 1344 162 234
= 1371 1
+ 39 439
+ 39 1375
= 1 1128
= 1128 1
+ 1375 39
= 1379 1
+ 439 39
+ 39 1381
= 1382 273
= 1381 1
+ 39 515
= 1385 273
refl 1385
law 1387
subst 1386 515 439 533 1388
+ 439 1
+ 39 528
= 1390 1391
spec 410 438 411
spec 1392 39 1393
subst 1384 1385 1375 1389 1394
refl 1382
law 1396
subst 1383 1381 1375 1395 1397
+ 1375 1
+ 39 1390
= 1399 1400
spec 410 439 411
spec 1401 39 1402
subst 1380 1382 1376 1398 1403
s 1375
= 1 1379
+ 1375 0
s 1407
= 1408 138
add0 1375
law 1410
refl 1408
law 1412
subst 1409 1407 1375 1411 1413
addS 1375 0
law 1415
subst 1380 1408 1405 1414 1416
refl 1379
law 1418
subst 1406 1379 1405 1417 1419
= 1128 138
= 1127 1
s 439
= 1 1381
+ 439 0
s 1425
= 1426 138
add0 439
law 1428
refl 1426
law 1430
subst 1427 1425 439 1429 1431
addS 439 0
law 1433
subst 1384 1426 1423 1432 1434
refl 1381
law 1436
subst 1424 1381 1423 1435 1437
= 1127 138
refl 1127
law 1440
subst 1439 166 439 595 1441
subst 1422 1423 1381 1438 1442
subst 1422 1381 1375 1395 1443
refl 1128
law 1445
subst 1421 1127 1375 1444 1446
subst 1378 1405 1379 1420 1447
subst 1378 1379 1376 1404 1448
subst 1377 1128 1376 1449 1446
+ 439 437
= 1451 1
+ 438 437
+ 39 1453
= 1454 273
= 1453 1
+ 437 437
+ 39 1457
= 1458 273
spec 522 437 523
refl 1458
law 1461
subst 1459 1457 439 1460 1462
spec 530 437 531
subst 1456 1458 1375 1463 1464
refl 1454
law 1466
subst 1455 1453 1375 1465 1467
spec 1392 437 1393
subst 1452 1454 1376 1468 1469
+ 439 162
= 1471 1390
refl 1471
law 1473
subst 1472 162 437 585 1474
+ 1 162
= 1371 1476
refl 1371
law 1478
subst 1477 166 439 595 1479
subst 1374 1471 1451 1475 1480
subst 1374 1451 1376 1470 1481
subst 1374 1376 1128 1450 1482
mp 1372 1373 1483
intro 1484
mp 1346 1370 1485
spec 160 1 234
mp 160 1486 1487
mp 1181 1341 1488
mp 1139 1176 1489
= 1173 211
= 1130 1
imp 1492 1151
spec 87 1173 234
spec 1493 211 1494
+ 208 243
+ 208 1496
+ 208 1497
+ 208 1498
+ 208 1499
+ 208 1500
+ 39 1501
+ 39 1502
+ 39 1503
+ 39 1504
= 1 171
= 171 1
* 253 439
* 261 439
= 1509 1
+ 439 1501
+ 156 260
+ 156 1512
+ 156 1513
+ 156 1514
+ 156 1515
+ 156 1516
+ 439 1517
= 1518 1
+ 438 1501
+ 39 1520
+ 438 1517
+ 39 1522
= 1523 273
= 1522 1
+ 437 1501
+ 39 1526
+ 437 1517
+ 39 1528
= 1529 273
spec 522 1501 523
refl 1527
law 1532
subst 1530 1526 1503 1531 1533
spec 530 1501 531
subst 1525 1527 1504 1534 1535
refl 1521
law 1537
subst 1524 1520 1504 1536 1538
spec 1392 1501 1393
subst 1519 1521 1505 1539 1540
* 39 439
* 243 439
+ 1542 1543
* 260 439
+ 1542 1545
= 1546 1
+ 439 1543
+ 439 1545
= 1549 1390
= 1545 1
+ 1497 1497
+ 1513 1513
= 1553 1
+ 1496 1497
+ 208 1555
+ 1512 1513
+ 156 1557
= 1558 317
= 1557 1
+ 243 1497
+ 208 1561
+ 260 1513
+ 156 1563
= 1564 317
spec 390 1497 396
refl 1562
law 1567
subst 1565 1561 1499 1566 1568
+ 1512 1
+ 156 388
= 1570 1571
spec 394 243 395
spec 1572 1497 1573
subst 1560 1562 1500 1569 1574
refl 1556
law 1576
subst 1559 1555 1500 1575 1577
+ 1513 1
+ 156 1570
= 1579 1580
spec 394 1496 395
spec 1581 1497 1582
subst 1554 1556 1501 1578 1583
* 208 439
+ 1585 1585
* 156 439
+ 1587 1587
= 1588 1
+ 1497 1585
+ 1513 1587
= 1591 1579
= 1587 1
* 208 39
* 208 438
+ 1594 1595
* 156 39
* 156 438
+ 1597 1598
= 1599 1
+ 208 1595
+ 156 1598
= 1602 317
= 1598 1
* 208 437
+ 1594 1605
* 156 437
+ 1597 1607
= 1608 1
+ 208 1605
+ 156 1607
= 1611 317
= 1607 1
+ 1594 1594
+ 1597 1597
= 1615 1
+ 208 1594
+ 156 1597
= 1618 317
spec 41 208 234
refl 1617
law 1621
subst 1619 1594 208 1620 1622
+ 1 1597
= 1615 1624
refl 1614
law 1626
subst 1625 1594 208 1620 1627
subst 1616 1617 243 1623 1628
* 156 273
* 156 1
+ 1597 1631
= 1630 1632
* 188 8
* 188 5
* 188 1
+ 1635 1636
= 1634 1637
all 1638
spec 62 208 234
spec 1639 39 1640
spec 1633 39 1641
subst 1613 1614 243 1629 1642
refl 1610
law 1644
subst 1612 1605 243 1643 1645
+ 1 1607
= 1608 1647
refl 1606
law 1649
subst 1648 1594 208 1620 1650
subst 1609 1610 1496 1646 1651
spec 1633 437 1641
subst 1604 1606 1496 1652 1653
refl 1601
law 1655
subst 1603 1595 1496 1654 1656
+ 1 1598
= 1599 1658
refl 1596
law 1660
subst 1659 1594 208 1620 1661
subst 1600 1601 1497 1657 1662
spec 1633 438 1641
subst 1593 1596 1497 1663 1664
refl 1590
law 1666
subst 1592 1585 1497 1665 1667
+ 1 1587
= 1588 1669
refl 1586
law 1671
subst 1670 1585 1497 1665 1672
subst 1589 1590 1552 1668 1673
* 260 1
+ 1631 1631
= 1675 1676
* 391 1
+ 1636 47
= 1678 1679
all 1680
spec 68 208 234
spec 1681 208 1682
spec 1677 439 1683
subst 1551 1586 1552 1674 1684
subst 1551 1552 1501 1584 1685
refl 1548
law 1687
subst 1550 1543 1501 1686 1688
+ 1 1545
= 1546 1690
= 1542 1
* 39 438
+ 929 1693
= 1694 1
+ 39 1693
= 1696 273
= 1693 1
* 39 437
+ 929 1699
= 1700 1
+ 39 1699
= 1702 273
= 1699 1
+ 929 929
= 1705 1
+ 39 929
= 1707 273
refl 1707
law 1709
subst 1708 929 39 986 1710
+ 1 929
= 1705 1712
refl 1705
law 1714
subst 1713 929 39 986 1715
subst 1706 1707 437 1711 1716
spec 993 39 994
subst 1704 1705 437 1717 1718
refl 1702
law 1720
subst 1703 1699 437 1719 1721
+ 1 1699
= 1700 1723
refl 1700
law 1725
subst 1724 929 39 986 1726
subst 1701 1702 438 1722 1727
spec 993 437 994
subst 1698 1700 438 1728 1729
refl 1696
law 1731
subst 1697 1693 438 1730 1732
+ 1 1693
= 1694 1734
refl 1694
law 1736
subst 1735 929 39 986 1737
subst 1695 1696 439 1733 1738
spec 993 438 994
subst 1692 1694 439 1739 1740
refl 1544
law 1742
subst 1691 1542 439 1741 1743
subst 1547 1548 1511 1689 1744
* 261 1
+ 43 1675
= 1746 1747
spec 482 243 483
spec 1748 439 1749
subst 1510 1544 1511 1745 1750
subst 1510 1511 1505 1541 1751
* 253 166
* 261 166
= 1754 1746
refl 1753
law 1756
subst 1755 166 439 595 1757
* 1 166
= 171 1759
= 170 1
= 170 855
refl 210
law 1763
subst 1762 209 243 715 1764
subst 1761 781 253 795 1765
refl 211
law 1767
subst 1760 210 253 1766 1768
subst 1507 1753 1508 1758 1769
subst 1507 1508 1505 1752 1770
subst 1506 211 1505 1771 1768
+ 1247 1499
+ 39 263
+ 1774 1515
= 1775 1
+ 255 1499
+ 39 1777
+ 263 1515
+ 39 1779
= 1780 273
= 1779 1
+ 254 1499
+ 39 1783
+ 262 1515
+ 39 1785
= 1786 273
= 1785 1
+ 253 1499
+ 39 1789
+ 261 1515
+ 39 1791
= 1792 273
= 1791 1
+ 243 1499
+ 39 1795
+ 260 1515
+ 39 1797
= 1798 273
spec 390 1499 396
refl 1796
law 1801
subst 1799 1795 1501 1800 1802
spec 405 1499 412
subst 1794 1796 1502 1803 1804
refl 1790
law 1806
subst 1793 1789 1502 1805 1807
spec 420 1499 421
subst 1788 1790 1503 1808 1809
refl 1784
law 1811
subst 1787 1783 1503 1810 1812
spec 429 1499 430
subst 1782 1784 1504 1813 1814
refl 1778
law 1816
subst 1781 1777 1504 1815 1817
+ 1774 1
+ 39 427
= 1819 1820
spec 410 255 411
spec 1821 1499 1822
subst 1776 1778 1505 1818 1823
+ 1247 1172
+ 1774 1129
= 1826 1819
= 1129 1
* 1376 208
* 1376 156
= 1830 1
* 1375 208
+ 690 1832
* 1375 156
+ 692 1834
= 1835 1
+ 208 1832
+ 156 1834
= 1838 317
= 1834 1
* 439 208
+ 690 1841
* 439 156
+ 692 1843
= 1844 1
+ 208 1841
+ 156 1843
= 1847 317
= 1843 1
* 438 208
+ 690 1850
* 438 156
+ 692 1852
= 1853 1
+ 208 1850
+ 156 1852
= 1856 317
= 1852 1
+ 690 687
+ 692 688
= 1860 1
+ 208 687
+ 156 688
= 1863 317
refl 1862
law 1865
subst 1864 687 243 709 1866
+ 1 688
= 1860 1868
refl 1859
law 1870
subst 1869 690 208 698 1871
subst 1861 1862 1496 1867 1872
spec 496 208 497
subst 1858 1859 1496 1873 1874
refl 1855
law 1876
subst 1857 1850 1496 1875 1877
+ 1 1852
= 1853 1879
refl 1851
law 1881
subst 1880 690 208 698 1882
subst 1854 1855 1497 1878 1883
spec 509 208 510
subst 1849 1851 1497 1884 1885
refl 1846
law 1887
subst 1848 1841 1497 1886 1888
+ 1 1843
= 1844 1890
refl 1842
law 1892
subst 1891 690 208 698 1893
subst 1845 1846 1498 1889 1894
* 1375 1
+ 43 440
= 1896 1897
spec 482 439 483
spec 1898 208 1899
subst 1840 1842 1498 1895 1900
refl 1837
law 1902
subst 1839 1832 1498 1901 1903
+ 1 1834
= 1835 1905
refl 1833
law 1907
subst 1906 690 208 698 1908
subst 1836 1837 1499 1904 1909
* 1376 1
+ 43 1896
= 1911 1912
spec 482 1375 483
spec 1913 208 1914
subst 1831 1833 1499 1910 1915
= 1129 710
refl 1172
law 1918
subst 1917 1128 1376 1449 1919
subst 1828 1829 1499 1916 1920
refl 1825
law 1922
subst 1827 1172 1499 1921 1923
+ 1 1129
= 1130 1925
refl 1173
law 1927
subst 1926 1171 1247 1298 1928
subst 1492 1825 1773 1924 1929
subst 1492 1773 1505 1824 1930
subst 1492 1505 211 1772 1931
mp 1491 1495 1932
mp 1135 1490 1933
mp 175 1125 1934
gen 1935
intro 1936
+ 1030 1
= 1938 156
imp 1939 71
all 1940
imp 1941 71
= 8 1030
imp 1943 71
all 1944
imp 1945 71
* 17 39
= 25 1947
imp 1948 71
all 1949
imp 1950 71
+ 1947 1
= 1952 5
imp 1953 71
all 1954
imp 1955 71
imp 1956 85
imp 1951 1957
spec 102 1 234
spec 101 40 1959
spec 1958 208 1960
= 1 40
spec 87 1 234
spec 86 40 1963
= 1 1030
refl 40
law 1966
subst 1965 40 1 1033 1967
mp 1962 1964 1968
mp 1946 1961 1969
= 317 156
imp 1971 71
all 1972
imp 1973 71
= 1952 188
imp 1975 71
all 1976
imp 1977 71
= 321 5
imp 1979 71
all 1980
imp 1981 71
imp 1982 1956
imp 1978 1983
* 89 39
+ 1985 1
= 1986 17
imp 1987 71
all 1988
imp 1989 71
= 1986 5
imp 1991 71
all 1992
imp 1993 71
imp 85 1994
imp 1990 1995
all 1996
spec 102 40 234
spec 1997 208 1998
spec 1984 208 1999
= 273 5
imp 2001 71
all 2002
imp 2003 71
= 25 17
imp 2005 71
all 2006
imp 2007 71
= 1952 57
imp 2009 71
all 2010
imp 2011 71
imp 2004 2012
imp 2008 2013
= 90 89
imp 2015 71
all 2016
imp 2017 71
* 89 17
+ 2019 1
= 2020 125
imp 2021 71
all 2022
imp 2023 71
imp 85 2024
imp 2018 2025
all 2026
spec 134 1 234
spec 133 1 2028
spec 2027 39 2029
spec 2014 1 2030
spec 74 1 234
mp 74 2031 2032
= 0 1
imp 2034 71
imp 2035 2004
imp 79 2036
spec 154 0 234
spec 2037 1 2038
spec 79 1 234
mp 79 2039 2040
refl 0
law 2042
subst 136 0 1 234 2043
mp 136 234 2044
intro 2045
mp 2035 2041 2046
mp 2004 2033 2047
mp 1942 2000 2048
= 208 208
= 156 1
imp 2051 1982
spec 87 208 234
spec 2052 208 2053
refl 208
law 2055
mp 2050 2054 2056
mp 1974 2049 2057
mp 1942 1970 2058
mp 160 234 2059
intro 2060
= 1 208
spec 86 208 1963
= 1 5
refl 1
law 2065
subst 2064 1 0 234 2066
* 0 0
= 1 2068
mul0 0
law 2070
refl 2068
law 2072
subst 2069 2068 0 2071 2073
subst 2062 0 1 2067 2074
mp 2062 2063 2075
mp 160 234 2076
intro 2077
mp 137 2061 2078
intro 2079
dne 2080
gen 2081
mp 161 1937 2082
intro 2083
+ 212 1
= 2085 17
imp 2086 71
all 2087
imp 2088 71
spec 143 1 234
mp 137 2090 234
s 104
+ 2092 1
= 2093 89
imp 2094 71
all 2095
imp 2096 71
spec 2095 1 234
+ 2092 5
= 2099 1
= 1 89
= 1 110
refl 112
law 2103
subst 2102 112 17 234 2104
refl 17
law 2106
subst 2101 17 112 2105 2107
= 2099 105
= 1 17
refl 5
law 2111
subst 2110 5 138 234 2112
+ 1 89
+ 39 2114
+ 89 138
+ 104 6
= 1 2117
= 2117 1
+ 89 273
+ 104 406
= 2121 1
+ 39 90
+ 104 5
+ 39 2124
= 2125 273
+ 1 104
= 105 2127
spec 15 89 234
spec 2128 1 2129
refl 2123
law 2131
subst 2126 90 2114 2130 2132
+ 104 273
+ 39 105
= 2134 2135
v n5
+ 2137 8
+ 2137 1
+ 5 2139
= 2138 2140
all 2141
spec 34 89 234
spec 2142 39 2143
spec 2136 1 2144
subst 2122 2123 2115 2133 2145
= 2117 105
refl 2116
law 2148
subst 2147 138 273 1098 2149
subst 2119 2120 2115 2146 2150
subst 2118 2116 2115 2151 2149
+ 39 89
+ 2153 1
+ 39 104
+ 2155 5
= 2156 1
+ 2155 1
= 2158 2135
spec 410 89 411
spec 2159 1 2160
subst 2157 2123 2115 2133 2161
= 2099 13
= 2092 1
+ 89 39
spec 2128 39 2129
+ 104 39
= 1 2167
= 2167 1
+ 89 0
s 2170
+ 104 0
s 2172
= 2173 138
add0 89
law 2175
refl 2171
law 2177
subst 2174 2170 89 2176 2178
addS 89 0
law 2180
subst 2169 2171 212 2179 2181
refl 2165
law 2183
subst 2168 2165 212 2182 2184
subst 2164 2165 2153 2166 2185
refl 2085
law 2187
subst 2163 212 2153 2186 2188
subst 2100 2154 2115 2162 2189
subst 2100 2115 2116 2152 2190
subst 2109 138 5 2113 2191
subst 2100 112 17 2108 2192
mp 2086 2098 2193
intro 2194
mp 2097 234 2195
intro 2196
gen 2197
mp 141 2091 2198
intro 2199
dne 2200
mp 2089 234 2201
intro 2202
= 17 5
= 89 1
= 89 90
= 1 2170
+ 17 0
add0 17
law 2209
refl 2208
law 2211
subst 2207 2208 17 2210 2212
subst 2206 0 1 2067 2213
subst 2205 25 5 234 2214
mp 2204 234 2215
intro 2216
dne 2217
mp 2089 234 2218
intro 2219
mp 137 2203 2220
intro 2221
dne 2222
mp 2089 234 2223
intro 2224
gen 2225
mp 84 234 2226
intro 2227
dne 2228
intro 2229
intro 2230
gen 2231
gen 2232
mp 155 2084 2233
intro 2234
= 138 0
imp 2236 71
= 6 138
imp 2238 71
all 2239
imp 2240 71
imp 2237 2241
imp 143 2242
all 2243
= 0 0
imp 2245 71
= 0 138
imp 2247 71
all 2248
imp 2249 71
imp 2246 2250
ind 143
mp 2245 234 2043
intro 2253
dne 2254
intro 2255
mp 2251 2252 2256
= 138 138
spec 2239 1 234
refl 138
law 2260
mp 2258 2259 2261
intro 2262
intro 2263
intro 2264
gen 2265
mp 2244 2257 2266
mp 144 2235 2267
intro 2268
* 2137 89
+ 2270 1
= 2271 123
imp 2272 71
all 2273
imp 2274 71
v n6
* 2276 104
+ 2277 1
= 2278 2270
imp 2279 71
all 2280
imp 2281 71
* 5 89
* 104 1
+ 2283 2284
+ 2270 2285
= 2286 123
spec 2280 2285 234
* 17 104
+ 2289 52
+ 2277 2290
* 1 89
= 2291 2292
+ 2137 5
= 1 2137
+ 2276 17
= 1 2296
refl 2294
law 2298
subst 2297 2294 104 234 2299
refl 104
law 2301
subst 2295 104 2294 2300 2302
* 2296 5
+ 2289 2304
+ 2277 2305
* 2296 1
= 2306 2307
= 1 2124
refl 90
law 2310
subst 2309 90 17 234 2311
subst 2101 17 90 2312 2107
= 2306 1
* 1 2137
* 89 2137
+ 2283 2316
+ 2315 2317
+ 52 2318
* 2294 90
* 2296 2124
= 1 2321
= 2321 1
+ 5 2137
* 2324 2114
+ 17 2276
+ 5 104
* 2326 2327
= 2328 1
+ 52 2283
+ 2315 2316
+ 2330 2331
* 5 17
+ 2333 2289
* 5 2276
* 104 2276
+ 2335 2336
+ 2334 2337
= 2338 1
+ 2283 2331
+ 52 2340
+ 2289 2337
+ 2333 2342
+ 2333 1
= 2343 2344
+ 2335 1
+ 2289 2346
+ 2289 1
+ 2335 2348
= 2347 2349
+ 2316 8
+ 2316 1
+ 5 2352
= 2351 2353
all 2354
spec 34 2283 234
spec 2355 2315 2356
spec 2350 2316 2357
refl 2341
law 2359
subst 2345 2340 2318 2358 2360
+ 2334 1
+ 2333 2348
= 2362 2363
* 17 89
+ 2365 5
+ 2366 1
+ 2365 8
= 2367 2368
all 2369
spec 23 52 234
spec 2370 2283 2371
spec 2364 2331 2372
subst 2339 2341 2319 2361 2373
* 5 2114
* 2137 2114
+ 2375 2376
* 17 2327
* 2276 2327
+ 2378 2379
= 2380 1
+ 2330 2376
+ 2334 2379
= 2383 2362
= 2379 1
* 2137 1
+ 2386 2270
* 2276 5
+ 2388 2277
= 2389 1
+ 2315 2270
+ 2335 2277
= 2392 2346
* 2276 1
* 1 2276
= 2394 2395
spec 54 2137 234
spec 2396 89 2397
refl 2391
law 2399
subst 2393 2270 2316 2398 2400
+ 1 2277
= 2389 2402
spec 2396 1 2397
refl 2387
law 2405
subst 2403 2386 2315 2404 2406
subst 2390 2391 2331 2401 2407
* 2276 8
+ 2388 2394
= 2409 2410
v n7
* 2412 8
* 2412 5
* 2412 1
+ 2414 2415
= 2413 2416
all 2417
spec 62 2137 234
spec 2418 1 2419
spec 2411 89 2420
subst 2385 2387 2331 2408 2421
refl 2382
law 2423
subst 2384 2376 2331 2422 2424
+ 1 2379
= 2380 2426
= 2378 1
+ 47 2283
+ 57 2289
+ 1 2289
= 2430 2431
* 1 17
= 58 2433
spec 54 5 234
spec 2434 1 2435
refl 2429
law 2437
subst 2432 47 52 2436 2438
* 89 8
* 89 1
+ 125 2441
= 2440 2442
all 2443
spec 62 5 234
spec 2444 1 2445
spec 60 89 2446
subst 2428 2429 2330 2439 2447
refl 2377
law 2449
subst 2427 2375 2330 2448 2450
subst 2381 2382 2332 2425 2451
* 2326 1
+ 58 2394
= 2453 2454
* 112 1
+ 2441 47
= 2456 2457
all 2458
spec 68 5 234
spec 2459 2137 2460
spec 2455 2114 2461
subst 2329 2377 2332 2452 2462
subst 2329 2332 2319 2374 2463
* 2324 90
* 2326 2124
= 2466 2453
refl 2465
law 2468
subst 2467 90 2114 2130 2469
* 1 2124
= 2321 2471
+ 2276 1
+ 1 2276
= 2473 2474
spec 15 2137 234
spec 2475 5 2476
refl 2320
law 2478
subst 2472 2294 2324 2477 2479
subst 2323 2465 2325 2470 2480
subst 2323 2325 2319 2464 2481
subst 2322 2320 2319 2482 2479
+ 2315 2283
+ 52 2484
+ 2316 2485
+ 2335 2289
+ 2333 2487
+ 2336 2488
= 2489 1
+ 2316 2484
+ 52 2491
+ 2336 2487
+ 2333 2493
= 2494 2344
= 2493 1
+ 2316 2283
+ 2315 2497
+ 2336 2289
+ 2335 2499
= 2500 2346
+ 2336 1
+ 1 2336
= 2502 2503
spec 15 2316 234
spec 2504 2283 2505
refl 2498
law 2507
subst 2501 2497 2317 2506 2508
+ 2336 2346
+ 2335 2502
= 2510 2511
* 2137 2412
+ 2513 8
+ 2513 1
+ 5 2515
= 2514 2516
all 2517
spec 34 2316 234
spec 2518 2315 2519
spec 2512 2283 2520
subst 2496 2498 2318 2509 2521
refl 2492
law 2523
subst 2495 2491 2318 2522 2524
+ 2336 2344
+ 2333 2502
= 2526 2527
spec 2518 52 2519
spec 2528 2484 2529
subst 2490 2492 2319 2525 2530
* 2294 1
+ 2283 2532
+ 2316 2533
+ 2336 2305
= 2535 2502
= 2305 1
+ 52 2315
+ 2283 2538
+ 2333 2335
+ 2289 2540
= 2541 1
+ 2283 2315
+ 52 2543
+ 2289 2335
+ 2333 2545
= 2546 2344
= 2348 2431
spec 15 2283 234
spec 2548 2315 2549
refl 2544
law 2551
subst 2547 2543 2484 2550 2552
+ 2289 2344
= 2554 2363
spec 2355 52 2356
spec 2555 2315 2556
subst 2542 2544 2485 2553 2557
= 2305 2348
= 2304 1
* 2324 1
* 2326 5
= 2562 1
+ 47 2386
+ 57 2388
= 2565 1
+ 52 2386
+ 2333 2388
= 2568 2344
refl 2567
law 2570
subst 2569 2386 2315 2404 2571
+ 1 2388
= 2565 2573
refl 2564
law 2575
subst 2574 47 52 2436 2576
subst 2566 2567 2538 2572 2577
spec 2455 1 2461
subst 2563 2564 2538 2578 2579
= 2304 52
refl 2532
law 2582
subst 2581 2294 2324 2477 2583
subst 2560 2561 2538 2580 2584
refl 2533
law 2586
subst 2559 2532 2538 2585 2587
subst 2537 2539 2485 2558 2588
refl 2534
law 2590
subst 2536 2533 2485 2589 2591
+ 1 2305
= 2306 2593
+ 2270 2533
refl 2595
law 2596
subst 2594 2270 2316 2398 2597
subst 2314 2534 2486 2592 2598
subst 2314 2486 2319 2531 2599
subst 2314 2319 2320 2483 2600
subst 2308 90 17 2313 2601
subst 2293 2294 104 2303 2602
mp 2287 2288 2603
intro 2604
mp 2282 234 2605
intro 2606
gen 2607
mp 93 234 2608
intro 2609
dne 2610
mp 2275 234 2611
intro 2612
gen 2613
mp 108 234 2614
intro 2615
dne 2616
intro 2617
intro 2618
gen 2619
gen 2620
gen 2621
gen 2622
mp 135 2269 2623
intro 2624
+ 2137 89
+ 2626 1
= 2627 110
imp 2628 71
all 2629
imp 2630 71
+ 2276 104
+ 2632 1
= 2633 2626
imp 2634 71
all 2635
imp 2636 71
+ 2626 8
= 2638 110
spec 2635 8 234
+ 2632 18
= 2641 2114
+ 2296 1
= 2641 2643
= 2641 1
+ 89 2137
+ 5 2646
+ 1 2647
+ 2294 90
+ 2296 2124
= 1 2650
= 2650 1
+ 2324 2114
+ 2326 2327
= 2654 1
+ 1 2646
+ 5 2656
+ 89 8
+ 5 90
= 2658 2659
all 2660
spec 34 5 234
spec 2661 1 2662
spec 32 2646 2663
+ 2137 2114
+ 5 2665
+ 2276 2327
+ 17 2667
= 2668 25
= 2667 1
+ 1 2626
+ 5 2632
= 2672 8
spec 2475 89 2476
refl 2671
law 2675
subst 2673 2626 2646 2674 2676
+ 2276 8
+ 5 2473
= 2678 2679
+ 2412 8
+ 2412 1
+ 5 2682
= 2681 2683
all 2684
spec 34 2137 234
spec 2685 1 2686
spec 2680 89 2687
subst 2670 2671 2656 2677 2688
refl 2666
law 2690
subst 2669 2665 2656 2689 2691
+ 2326 1
+ 17 2473
= 2693 2694
+ 112 1
= 2696 2658
all 2697
spec 23 5 234
spec 2698 2137 2699
spec 2695 2114 2700
subst 2655 2666 2657 2692 2701
subst 2655 2657 2648 2664 2702
+ 2324 90
+ 2326 2124
= 2705 2693
refl 2704
law 2707
subst 2706 90 2114 2130 2708
+ 1 2124
= 2650 2710
refl 2649
law 2712
subst 2711 2294 2324 2477 2713
subst 2652 2704 2653 2709 2714
subst 2652 2653 2648 2703 2715
subst 2651 2649 2648 2716 2713
+ 2646 13
+ 104 2276
+ 5 17
+ 2719 2720
= 2721 1
+ 1 2324
+ 89 2723
+ 5 2326
+ 104 2725
= 2726 1
+ 89 2324
+ 1 2728
+ 104 2326
+ 5 2730
= 2731 8
+ 104 25
+ 17 105
= 2733 2734
spec 2142 5 2143
spec 2735 2137 2736
refl 2729
law 2738
subst 2732 2728 2647 2737 2739
+ 104 8
+ 5 105
= 2741 2742
spec 2142 1 2143
spec 2743 2324 2744
subst 2727 2729 2648 2740 2745
+ 2137 13
+ 89 2747
+ 2276 2720
+ 104 2749
= 2750 105
= 2749 1
+ 1 2294
+ 5 2296
= 2754 8
refl 2753
law 2756
subst 2755 2294 2324 2477 2757
spec 2680 5 2687
subst 2752 2753 2723 2758 2759
refl 2748
law 2761
subst 2751 2747 2723 2760 2762
+ 2719 1
+ 104 2473
= 2764 2765
+ 2294 1
= 2767 2138
all 2768
spec 23 89 234
spec 2769 2137 2770
spec 2766 13 2771
subst 2722 2748 2724 2763 2772
subst 2722 2724 2648 2746 2773
+ 2646 8
+ 2719 18
= 2776 2764
+ 1 17
= 25 2778
spec 15 5 234
spec 2779 1 2780
refl 2775
law 2782
subst 2777 8 13 2781 2783
+ 1 18
= 2641 2785
refl 2638
law 2787
subst 2786 2626 2646 2674 2788
subst 2645 2775 2718 2784 2789
subst 2645 2718 2648 2774 2790
subst 2645 2648 2649 2717 2791
subst 2644 90 17 2313 2792
subst 2642 2294 104 2303 2793
mp 2639 2640 2794
intro 2795
mp 2637 234 2796
intro 2797
gen 2798
mp 93 234 2799
intro 2800
dne 2801
mp 2631 234 2802
intro 2803
gen 2804
mp 108 234 2805
intro 2806
dne 2807
intro 2808
intro 2809
gen 2810
gen 2811
gen 2812
gen 2813
mp 122 2625 2814
intro 2815
= 105 17
imp 2817 71
all 2818
imp 2819 71
= 2139 89
imp 2821 71
all 2822
imp 2823 71
= 2741 17
spec 2822 8 234
+ 2137 18
= 2827 1
= 2827 13
= 1 104
+ 2137 17
= 1 2831
refl 2124
law 2833
subst 2832 2124 89 234 2834
refl 89
law 2836
subst 2830 89 2124 2835 2837
+ 1 2327
+ 2124 1
+ 2831 5
= 1 2841
= 2841 1
+ 2327 1
+ 17 2137
+ 2845 5
= 2846 1
+ 5 2127
spec 32 104 2663
+ 17 2294
= 2850 25
+ 1 2137
= 2139 2852
spec 15 104 234
spec 2853 1 2854
refl 2742
law 2856
subst 2851 105 2127 2855 2857
+ 2845 1
+ 17 2139
= 2859 2860
spec 2698 104 2699
spec 2861 1 2862
subst 2847 2742 2848 2858 2863
subst 2847 2848 2839 2849 2864
= 2841 13
spec 2853 5 2854
refl 2840
law 2868
subst 2866 2124 2327 2867 2869
subst 2843 2844 2839 2865 2870
subst 2842 2840 2839 2871 2869
+ 104 13
+ 2137 2720
= 2874 1
+ 5 2831
= 2876 8
refl 2710
law 2878
subst 2877 2124 2327 2867 2879
all 2680
spec 34 104 234
spec 2881 1 2882
spec 2141 5 2883
subst 2875 2710 2839 2880 2884
= 2827 2139
refl 2741
law 2887
subst 2886 8 13 2781 2888
subst 2828 2873 2839 2885 2889
subst 2828 2839 2840 2872 2890
subst 2829 2124 89 2838 2891
subst 2828 90 17 2313 2892
mp 2825 2826 2893
intro 2894
mp 2824 234 2895
intro 2896
gen 2897
mp 93 234 2898
intro 2899
dne 2900
mp 2820 234 2901
intro 2902
gen 2903
mp 93 234 2904
intro 2905
dne 2906
intro 2907
intro 2908
gen 2909
gen 2910
gen 2911
mp 103 2816 2912
intro 2913
= 1084 1
spec 83 0 234
= 2208 1
add0 5
law 2918
subst 2917 5 1 234 2919
mp 2915 2916 2920
intro 2921
intro 2922
gen 2923
gen 2924
mp 88 2914 2925
intro 2926
spec 77 1 234
spec 3 1 234
mp 3 2928 2929
intro 2930
gen 2931
mp 80 2927 2932
intro 2933
= 1082 1
spec 72 0 234
mp 2935 2936 1088
intro 2937
gen 2938
mp 75 2934 2939
intro 2940
+ 89 17
* 2942 5
= 2943 1
* 1 18
* 5 2942
= 2946 1
+ 2433 52
+ 2283 2333
= 2949 1
+ 58 52
+ 125 2333
+ 125 1
= 2952 2953
spec 54 1 234
spec 53 5 2955
refl 2951
law 2957
subst 2954 52 47 2956 2958
+ 1 2333
= 2949 2960
spec 53 17 2955
refl 2948
law 2963
subst 2961 2433 58 2962 2964
subst 2950 2951 65 2959 2965
* 5 90
+ 2283 47
= 2967 2968
spec 61 17 1040
spec 2969 5 2970
subst 2947 2948 65 2966 2971
* 2942 1
* 1 2942
= 2973 2974
spec 54 18 234
spec 2975 1 2976
subst 2944 2945 65 2972 2977
gen 2978
gen 2979
gen 2980
mp 69 2941 2981
intro 2982
+ 5 138
* 17 2984
* 17 138
+ 57 2986
= 2985 2987
imp 60 2988
all 2989
* 5 1082
* 5 0
+ 47 2992
= 2991 2993
ind 60
* 17 1084
= 2996 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 3000 3001
* 17 0
= 1 3003
mul0 5
law 3005
refl 2992
law 3007
subst 3004 2992 0 3006 3008
refl 2999
law 3010
subst 3002 0 2992 3009 3011
= 1 3000
add0 47
law 3014
subst 3013 2999 47 3015 3011
subst 2998 2999 2993 3012 3016
= 2996 58
refl 2991
law 3019
subst 3018 1082 1 1088 3020
subst 2997 47 2993 3017 3021
mp 2994 2995 3022
+ 17 6
* 89 3024
= 3025 1
* 17 9
s 18
* 89 3028
= 3029 1
+ 56 17
* 89 18
+ 3032 89
= 3033 1
+ 59 17
+ 2019 125
+ 3036 89
= 3037 1
+ 58 17
+ 57 3039
+ 125 89
+ 2019 3041
= 3042 2020
* 89 6
= 1 3044
mulS 17 1
law 3046
refl 2986
law 3048
subst 3045 2986 3039 3047 3049
refl 3040
law 3051
subst 3043 3039 2986 3050 3052
+ 3036 1
+ 2019 2953
= 3054 3055
* 104 89
+ 3057 5
+ 3058 1
+ 3057 8
= 3059 3060
all 3061
spec 23 57 234
spec 3062 58 3063
spec 3056 17 3064
subst 3038 3040 2987 3053 3065
= 3033 2114
refl 3031
law 3068
subst 3067 56 59 234 3069
subst 3034 3035 2987 3066 3070
mulS 17 8
law 3072
subst 3030 3031 2987 3071 3073
= 3025 2441
addS 5 1
law 3076
refl 2985
law 3078
subst 3075 2984 9 3077 3079
subst 3026 3027 2987 3074 3080
intro 3081
gen 3082
mp 2990 3023 3083
gen 3084
gen 3085
mp 63 2983 3086
intro 3087
* 5 138
* 138 5
= 3089 3090
imp 53 3091
all 3092
* 1 0
= 3094 36
ind 53
= 2992 1
* 0 5
= 1 3098
spec 37 1 234
refl 36
law 3101
subst 3099 36 0 3100 3102
mul0 1
law 3104
subst 3097 0 36 3103 3105
mp 3095 3096 3106
* 17 6
= 3108 1
+ 47 5
+ 57 17
= 3111 1
+ 52 5
* 6 17
= 1 3114
spec 50 1 234
spec 49 5 3116
refl 3090
law 3118
subst 3115 3090 3113 3117 3119
= 3111 2778
refl 3110
law 3122
subst 3121 47 52 234 3123
subst 3112 3113 3090 3120 3124
mulS 5 1
law 3126
subst 3109 3110 3090 3125 3127
intro 3128
gen 3129
mp 3093 3107 3130
gen 3131
mp 55 3088 3132
intro 3133
* 6 138
+ 3089 138
= 3135 3136
imp 49 3137
all 3138
* 138 0
+ 3094 0
= 3140 3141
ind 49
* 6 0
= 3144 1
+ 2992 0
= 1 3146
add0 3094
law 3148
refl 3141
law 3150
subst 3147 3141 3094 3149 3151
= 1 2992
refl 3094
law 3154
subst 3153 3094 0 3105 3155
subst 2034 3094 3141 3152 3156
mul0 138
law 3158
subst 3145 0 3141 3157 3159
mp 3142 3143 3160
* 146 6
= 3162 1
+ 46 6
* 146 5
+ 3165 146
= 3166 1
+ 48 6
+ 57 5
+ 3169 146
= 3170 1
+ 48 5
s 3172
+ 3169 17
s 3174
= 3175 1
+ 3110 1
s 3177
+ 3111 5
s 3179
= 3180 1
+ 3110 138
+ 3111 6
+ 1 6
= 3183 3184
= 1 3108
refl 3089
law 3187
subst 3186 3089 3110 3127 3188
refl 3182
law 3190
subst 3185 3110 3089 3189 3191
= 1 3183
addS 3110 1
law 3194
subst 3193 3182 3178 3195 3191
subst 3181 3182 3136 3192 3196
= 3175 138
+ 3169 1
+ 3001 5
= 3199 3200
+ 2019 5
+ 3202 1
+ 2020 5
= 3203 3204
all 3205
spec 29 47 234
spec 3206 1 3207
spec 3201 5 3208
refl 3173
law 3210
subst 3198 3172 3177 3209 3211
subst 3176 3178 3136 3197 3212
addS 48 5
law 3214
subst 3171 3173 3136 3213 3215
+ 1 146
= 3166 3217
refl 3164
law 3219
subst 3218 46 48 234 3220
subst 3167 3168 3136 3216 3221
mulS 6 1
law 3223
subst 3163 3164 3136 3222 3224
intro 3225
gen 3226
mp 3139 3161 3227
gen 3228
mp 51 3134 3229
intro 3230
* 39 138
= 3232 138
imp 44 3233
all 3234
* 39 0
= 3236 0
ind 44
mul0 39
law 3239
mp 3237 3238 3240
* 39 6
= 3242 1
+ 43 39
+ 445 39
= 3245 1
+ 43 0
s 3247
+ 445 0
s 3249
= 3250 1
s 43
s 445
= 3253 138
refl 3252
law 3255
subst 3254 43 1 234 3256
= 3250 138
add0 43
law 3259
refl 3248
law 3261
subst 3258 3247 43 3260 3262
subst 3251 3252 138 3257 3263
addS 43 0
law 3265
subst 3246 3248 138 3264 3266
mulS 39 1
law 3268
subst 3243 3244 138 3267 3269
intro 3270
gen 3271
mp 3235 3241 3272
mp 45 3231 3273
intro 3274
= 1030 1
+ 3094 1
+ 2992 5
= 3278 1
= 3278 13
refl 3277
law 3281
subst 3280 3094 0 3105 3282
subst 3279 2 1 2929 3283
mulS 1 0
law 3285
subst 3276 3277 1 3284 3286
gen 3287
mp 42 3275 3288
intro 3289
* 0 138
= 3291 0
imp 37 3292
all 3293
= 2068 0
ind 37
mp 3295 3296 2071
* 0 6
= 3298 1
+ 36 0
+ 3098 0
= 3301 1
add0 36
law 3303
subst 3302 36 0 234 3304
mulS 0 1
law 3306
subst 3299 3300 0 3305 3307
intro 3308
gen 3309
mp 3294 3297 3310
mp 38 3290 3311
intro 3312
+ 89 18
= 3314 1
+ 2942 5
= 3316 1
+ 2720 1
+ 17 89
+ 3319 1
+ 17 90
= 3320 3321
spec 2698 17 2699
spec 3322 1 3323
= 3316 13
= 90 2114
spec 15 17 234
spec 3326 5 3327
refl 19
law 3329
subst 3325 18 2720 3328 3330
subst 3317 3318 31 3324 3331
= 1 3316
+ 2942 1
+ 89 25
= 3334 3335
= 2840 2741
all 3337
spec 23 17 234
spec 3338 5 3339
spec 3336 1 3340
subst 3333 19 20 3341 3330
subst 3315 19 31 3332 3342
gen 3343
gen 3344
gen 3345
mp 35 3313 3346
intro 3347
+ 17 13
+ 112 17
= 1 3350
spec 3338 1 3339
spec 2697 5 3352
refl 26
law 3354
subst 3351 26 3349 3353 3355
= 3314 90
refl 20
law 3358
subst 3357 8 13 2781 3359
subst 3315 3349 26 3356 3360
subst 3317 20 26 3361 3341
gen 3362
gen 3363
gen 3364
mp 30 3348 3365
intro 3366
+ 18 138
+ 17 2984
= 3368 3369
imp 21 3370
all 3371
+ 8 0
+ 5 1082
= 3373 3374
ind 21
+ 18 0
= 3377 1
= 18 25
= 1 1084
refl 1082
law 3381
subst 3380 1082 1 1088 3382
refl 8
law 3384
subst 3379 1 1082 3383 3385
add0 8
law 3387
subst 3378 8 3374 3386 3388
mp 3375 3376 3389
+ 2942 6
= 3391 1
s 19
s 3316
= 3394 1
s 20
s 3314
= 3397 1
+ 17 9
+ 89 3028
= 3400 90
= 1 3024
refl 2984
law 3403
subst 3402 2984 9 3077 3404
refl 3399
law 3406
subst 3401 9 2984 3405 3407
= 1 3400
addS 17 8
law 3410
subst 3409 3399 3396 3411 3407
subst 3398 3399 3369 3408 3412
= 3394 138
refl 3393
law 3415
subst 3414 19 20 234 3416
subst 3395 3396 3369 3413 3417
addS 18 1
law 3419
subst 3392 3393 3369 3418 3420
intro 3421
gen 3422
mp 3372 3390 3423
gen 3424
gen 3425
mp 24 3367 3426
intro 3427
+ 138 5
= 2984 3429
imp 14 3430
all 3431
= 1082 2
ind 14
+ 0 5
= 1 3435
refl 2
law 3437
subst 3436 2 1 2929 3438
subst 2915 1 2 3439 1088
mp 3433 3434 3440
= 3024 1
= 3028 1
s 13
+ 6 17
= 1 3445
spec 11 1 234
spec 10 5 3447
refl 3429
law 3449
subst 3446 3429 3444 3448 3450
= 3028 138
refl 9
law 3453
subst 3452 8 13 234 3454
subst 3443 3444 3429 3451 3455
subst 3442 9 3429 3456 3077
intro 3457
gen 3458
mp 3432 3441 3459
gen 3460
mp 16 3428 3461
intro 3462
+ 6 138
s 2984
= 3464 3465
imp 10 3466
all 3467
+ 138 0
= 3469 1083
ind 10
+ 6 0
= 3472 1
subst 2238 1 1082 3383 2261
add0 138
law 3475
subst 3473 138 1083 3474 3476
mp 3470 3471 3477
+ 146 6
= 3479 1
s 7
+ 146 5
s 3482
= 3483 1
s 9
s 3028
= 3486 138
refl 3485
law 3488
subst 3487 9 2984 3405 3489
= 3483 138
refl 3481
law 3492
subst 3491 7 9 234 3493
subst 3484 3485 3465 3490 3494
addS 6 1
law 3496
subst 3480 3481 3465 3495 3497
intro 3498
gen 3499
mp 3468 3478 3500
gen 3501
mp 12 3463 3502
intro 3503
+ 0 138
= 3505 138
imp 3 3506
all 3507
+ 0 0
= 3509 0
ind 3
add0 0
law 3512
mp 3510 3511 3513
+ 0 6
= 3515 1
s 2
s 3435
= 3518 138
refl 3517
law 3520
subst 3519 2 1 234 3521
addS 0 1
law 3523
subst 3516 3517 138 3522 3524
intro 3525
gen 3526
mp 3508 3514 3527
mp 4 3504 3528"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) * ((Nat.succ n0) * (Nat.succ n0))) + (Nat.succ 0)) + n1) = ((((Nat.succ (Nat.succ 0)) * (n0 * n0)) + (Nat.succ 0)) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * ((Nat.succ n0) * (Nat.succ n0))) + (Nat.succ 0)) + n1) = ((((Nat.succ (Nat.succ 0)) * (n0 * n0)) + (Nat.succ 0)) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) :=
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
