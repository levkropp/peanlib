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
z
= 0 1
v n0
= 3 1
imp 2 4
s 1
+ 6 3
v n2
= 7 8
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
v n3
= 15 16
imp 17 10
all 18
imp 19 10
* 8 0
+ 21 3
= 22 16
imp 23 10
imp 20 24
imp 25 10
imp 26 10
all 27
imp 28 10
imp 13 29
imp 30 10
imp 5 31
imp 32 10
all 24
imp 34 10
imp 33 35
all 36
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 202 6
imp 209 89
all 210
imp 211 89
all 212
s 107
= 7 214
imp 215 89
all 216
imp 217 89
* 214 1
+ 219 5
= 220 17
imp 221 89
all 222
imp 223 89
imp 224 89
imp 218 225
imp 226 89
imp 227 89
all 228
imp 229 89
all 230
all 231
= 7 107
imp 233 89
all 234
imp 235 89
+ 69 1
= 237 107
imp 238 89
imp 236 239
imp 240 89
imp 241 89
all 242
imp 243 89
imp 244 89
all 245
imp 246 89
imp 206 247
all 248
all 249
= 17 0
= 1 107
imp 251 252
= 202 107
imp 254 89
all 255
imp 256 89
* 107 1
+ 258 5
= 259 122
imp 260 89
all 261
imp 262 89
imp 263 89
imp 236 264
imp 265 89
imp 257 266
imp 267 89
imp 253 268
imp 269 89
imp 241 270
all 271
all 272
all 273
all 274
= 5 0
= 1 17
imp 276 277
= 202 17
imp 279 89
all 280
imp 281 89
= 7 17
imp 283 89
all 284
imp 285 89
+ 70 5
= 287 107
imp 288 89
all 289
imp 290 89
imp 291 89
imp 286 292
imp 293 89
imp 282 294
imp 295 89
imp 278 296
imp 297 89
imp 298 89
all 299
imp 300 89
all 301
all 302
imp 186 286
all 304
all 305
s 122
+ 307 1
v n5
s 309
= 308 310
imp 311 89
all 312
imp 313 89
* 307 5
+ 315 107
= 316 309
* 307 1
+ 318 17
= 319 309
imp 320 190
imp 317 321
imp 314 322
all 323
all 324
all 325
all 326
all 327
all 328
+ 214 1
= 330 309
imp 331 89
all 332
imp 333 89
* 122 107
+ 335 17
= 336 309
imp 337 89
imp 334 338
imp 339 89
= 7 309
imp 341 89
all 342
imp 343 89
* 122 5
+ 345 1
= 346 309
imp 347 89
imp 344 348
imp 349 89
= 107 5
= 17 1
imp 352 89
imp 351 353
imp 354 89
imp 350 355
imp 340 356
all 357
all 358
all 359
all 360
all 361
all 362
imp 251 276
= 7 122
imp 365 89
all 366
imp 367 89
* 107 17
+ 369 1
= 370 122
imp 371 89
imp 368 372
imp 373 89
imp 374 89
all 375
imp 376 89
imp 257 377
imp 378 89
imp 364 379
imp 380 89
imp 270 241
imp 381 382
imp 257 383
all 384
all 385
all 386
all 387
imp 270 238
imp 381 389
all 390
all 391
all 392
all 393
imp 270 89
all 395
= 1 122
imp 276 397
= 287 309
imp 399 89
all 400
imp 401 89
imp 402 89
imp 286 403
imp 404 89
imp 282 405
imp 406 89
imp 398 407
imp 408 89
imp 409 89
all 410
imp 411 89
hyp
spec 302 17 413
spec 412 5 414
all 372
imp 416 89
spec 372 1 413
= 107 0
imp 419 251
= 202 122
imp 421 89
all 422
imp 423 89
+ 335 1
= 425 309
imp 426 89
imp 344 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 424 432
imp 433 89
imp 420 434
imp 435 89
imp 419 397
* 122 1
+ 438 5
= 439 309
imp 440 89
all 441
imp 442 89
imp 443 89
imp 368 444
imp 445 89
imp 424 446
imp 447 89
imp 437 448
imp 449 89
imp 450 371
imp 436 451
= 122 0
imp 453 276
= 202 309
imp 455 89
all 456
imp 457 89
v n6
= 7 459
imp 460 89
all 461
imp 462 89
* 309 17
+ 464 1
= 465 459
imp 466 89
imp 463 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 458 472
imp 473 89
imp 454 474
imp 475 89
= 1 309
imp 453 477
* 309 1
+ 479 5
= 480 459
imp 481 89
all 482
imp 483 89
imp 484 89
imp 344 485
imp 486 89
imp 458 487
imp 488 89
imp 478 489
imp 490 89
imp 491 347
imp 476 492
all 493
v n7
= 370 495
imp 496 89
imp 368 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 257 502
imp 503 89
imp 364 504
imp 505 89
= 1 459
imp 251 507
= 259 495
imp 509 89
all 510
imp 511 89
imp 512 89
imp 236 513
imp 514 89
imp 257 515
imp 516 89
imp 508 517
imp 518 89
= 237 459
imp 519 520
imp 506 521
all 522
all 523
spec 393 107 413
spec 524 17 525
spec 494 5 526
spec 452 1 527
mp 381 528 413
mp 270 529 413
mp 238 418 530
intro 531
mp 417 413 532
intro 533
gen 534
mp 396 415 535
intro 536
dne 537
intro 538
gen 539
gen 540
gen 541
intro 542
imp 251 89
imp 450 374
imp 436 545
imp 424 546
imp 491 350
imp 476 548
imp 458 549
all 550
imp 520 89
imp 236 552
imp 553 89
imp 519 554
imp 506 555
imp 257 556
all 557
all 558
spec 387 107 413
spec 559 17 560
spec 551 5 561
spec 547 1 562
= 0 17
imp 564 89
= 2 107
imp 566 89
all 567
imp 568 89
= 0 1
imp 570 89
imp 571 206
imp 97 572
spec 196 0 413
spec 573 17 574
spec 97 17 413
mp 569 575 576
refl 0
law 578
subst 177 0 17 413 579
mp 251 413 580
intro 581
mp 565 577 582
mp 257 563 583
mp 381 584 413
mp 270 585 413
mp 238 413 413
intro 587
intro 588
mp 240 586 589
intro 590
dne 591
mp 238 413 592
intro 593
+ 369 5
= 595 1
mp 253 413 413
intro 597
intro 598
mp 269 413 599
intro 600
dne 601
mp 251 602 413
spec 3 1 413
= 595 13
= 369 1
* 0 5
spec 49 5 413
* 1 17
= 369 609
refl 69
law 611
subst 610 17 0 413 612
subst 606 607 0 608 613
refl 237
law 615
subst 605 69 0 614 616
subst 596 2 1 604 617
subst 596 1 107 603 618
mp 238 413 619
intro 620
mp 544 594 621
intro 622
dne 623
intro 624
intro 625
gen 626
gen 627
gen 628
gen 629
mp 394 543 630
intro 631
mp 378 413 413
intro 633
intro 634
mp 380 413 635
intro 636
dne 637
mp 257 638 413
= 155 122
imp 640 89
all 641
imp 642 89
= 595 122
imp 644 89
imp 643 645
imp 646 89
+ 438 17
= 648 309
imp 649 89
all 650
imp 651 89
imp 652 89
imp 643 653
imp 654 89
imp 334 650
imp 656 89
* 309 122
+ 658 1
= 659 459
imp 660 89
imp 463 661
imp 662 89
= 107 1
= 5 17
imp 665 89
imp 664 666
= 155 309
imp 668 89
all 669
imp 670 89
+ 335 5
= 672 309
imp 673 89
imp 671 674
imp 675 89
= 330 459
imp 677 89
all 678
imp 679 89
+ 658 17
= 681 459
imp 682 89
imp 680 683
imp 684 89
* 309 5
+ 686 1
= 687 459
imp 688 89
imp 463 689
imp 690 89
= 122 5
imp 692 353
imp 693 89
imp 691 694
imp 685 695
= 308 495
imp 697 89
all 698
imp 699 89
* 459 309
+ 701 107
= 702 495
imp 703 89
imp 700 704
imp 705 89
= 7 495
imp 707 89
all 708
imp 709 89
* 459 5
+ 711 1
= 712 495
imp 713 89
imp 710 714
imp 715 89
= 309 5
imp 664 89
imp 717 718
imp 719 89
imp 716 720
imp 706 721
all 722
v n8
= 330 724
imp 725 89
all 726
imp 727 89
* 495 459
+ 729 17
= 730 724
imp 731 89
imp 728 732
imp 733 89
= 7 724
imp 735 89
all 736
imp 737 89
* 495 5
+ 739 1
= 740 724
imp 741 89
imp 738 742
imp 743 89
= 459 5
imp 745 353
imp 746 89
imp 744 747
imp 734 748
all 749
all 750
v n9
= 330 752
imp 753 89
all 754
imp 755 89
* 724 107
+ 757 17
= 758 752
imp 759 89
imp 756 760
imp 761 89
= 7 752
imp 763 89
all 764
imp 765 89
* 724 5
+ 767 1
= 768 752
imp 769 89
imp 766 770
imp 771 89
imp 772 355
imp 762 773
all 774
all 775
all 776
v n10
= 336 778
imp 779 89
imp 334 780
imp 781 89
= 346 778
imp 783 89
imp 344 784
imp 785 89
imp 786 355
imp 782 787
all 788
all 789
all 790
all 791
spec 362 309 413
spec 792 122 793
spec 777 107 794
spec 751 5 795
spec 723 1 796
spec 696 17 797
mp 676 798 413
mp 657 799 413
mp 665 413 413
intro 801
intro 802
mp 667 800 803
intro 804
dne 805
subst 663 5 17 806 413
intro 807
mp 334 413 413
mp 649 809 413
intro 810
mp 657 808 811
mp 340 413 812
intro 813
gen 814
mp 651 413 815
intro 816
dne 817
intro 818
mp 652 413 413
intro 820
intro 821
mp 654 413 822
intro 823
dne 824
mp 652 819 825
intro 826
mp 643 413 413
intro 828
intro 829
mp 654 413 830
intro 831
dne 832
mp 643 827 833
intro 834
= 5 122
imp 419 836
imp 424 655
imp 838 89
imp 837 839
mp 838 413 413
intro 841
intro 842
mp 840 413 843
intro 844
dne 845
mp 424 846 413
mp 655 835 847
intro 848
mp 371 413 413
intro 850
intro 851
mp 373 413 852
intro 853
dne 854
mp 371 849 855
intro 856
mp 368 413 413
intro 858
intro 859
mp 373 413 860
intro 861
dne 862
mp 368 857 863
intro 864
mp 374 865 413
mp 647 413 866
intro 867
gen 868
mp 376 639 869
intro 870
dne 871
intro 872
intro 873
intro 874
gen 875
gen 876
gen 877
gen 878
mp 388 632 879
intro 880
= 309 179
imp 882 89
all 883
spec 207 122 413
= 202 214
imp 886 89
all 887
imp 888 89
= 202 307
imp 890 89
all 891
imp 892 89
= 308 5
imp 894 89
all 895
imp 896 89
imp 897 206
imp 893 898
imp 103 206
imp 282 900
all 901
spec 120 51 413
spec 902 154 903
spec 899 122 904
imp 97 212
spec 161 0 413
spec 906 17 907
mp 569 908 576
mp 889 905 909
intro 809
intro 911
mp 339 413 912
intro 913
dne 914
mp 334 910 915
mp 458 885 916
= 122 17
imp 351 89
imp 918 919
imp 920 89
= 308 6
imp 922 89
all 923
imp 924 89
* 179 122
+ 926 107
= 927 459
imp 928 89
imp 925 929
imp 930 89
* 179 17
+ 932 5
= 933 459
imp 934 89
imp 159 935
imp 936 89
= 108 309
imp 938 89
all 939
imp 940 89
+ 309 1
= 942 107
imp 943 89
all 944
imp 945 89
+ 459 1
= 947 5
imp 948 89
all 949
imp 950 89
= 8 459
imp 952 89
all 953
imp 954 89
= 309 1
imp 955 956
imp 951 957
spec 200 122 413
spec 958 17 959
= 330 154
imp 961 89
all 962
imp 963 89
* 6 107
+ 965 17
= 966 495
+ 58 122
= 968 495
= 8 122
imp 970 89
all 971
imp 972 89
imp 969 973
imp 967 974
imp 964 975
= 308 214
imp 977 89
all 978
imp 979 89
* 154 5
+ 981 107
= 982 724
* 154 1
+ 984 309
= 985 724
imp 986 190
imp 983 987
imp 980 988
all 989
+ 310 1
= 991 307
imp 992 89
all 993
imp 994 89
* 214 5
+ 996 122
= 997 752
+ 219 17
= 999 752
imp 1000 190
imp 998 1001
imp 995 1002
all 1003
all 1004
= 316 778
= 319 778
imp 1007 190
imp 1006 1008
imp 314 1009
all 1010
all 1011
all 1012
v n11
= 316 1014
= 319 1014
imp 1016 190
imp 1015 1017
imp 314 1018
all 1019
all 1020
all 1021
all 1022
spec 328 459 413
spec 1023 1 1024
spec 1013 5 1025
spec 1005 107 1026
spec 990 17 1027
spec 976 122 1028
mp 159 1029 413
mp 934 1030 413
mp 928 1031 413
mp 946 960 1032
= 991 154
imp 1034 89
all 1035
imp 1036 89
* 6 309
+ 1038 122
= 1039 495
+ 58 17
= 1041 495
imp 1042 955
imp 1040 1043
imp 1037 1044
s 459
+ 1046 1
= 1047 214
imp 1048 89
all 1049
imp 1050 89
+ 981 309
= 1052 724
+ 984 107
= 1054 724
imp 1055 190
imp 1053 1056
imp 1051 1057
all 1058
s 495
+ 1060 1
= 1061 307
imp 1062 89
all 1063
imp 1064 89
+ 996 459
= 1066 752
imp 1067 1001
imp 1065 1068
all 1069
all 1070
spec 1013 107 1025
spec 1071 5 1072
spec 1059 122 1073
spec 1045 17 1074
mp 925 1075 413
mp 928 1076 413
mp 934 1077 413
mp 941 1033 1078
mp 918 413 1079
+ 926 5
= 927 1081
+ 1 122
= 1083 42
imp 1084 918
+ 1 309
= 1086 13
imp 1087 717
all 1088
spec 46 107 413
spec 1089 5 1090
spec 1085 926 1091
= 1039 1
= 495 1
= 966 1041
refl 122
law 1096
subst 477 122 17 1079 1097
refl 933
law 1099
subst 1095 17 122 1098 1100
= 1 966
subst 1102 933 459 413 1100
subst 1094 933 1081 1101 1103
subst 1093 459 1081 1104 413
mp 1082 1092 1105
mp 351 1080 1106
intro 1107
intro 1108
mp 934 413 413
intro 1110
intro 1111
mp 936 413 1112
intro 1113
dne 1114
mp 934 1109 1115
intro 1116
mp 159 413 413
intro 1118
intro 1119
mp 936 413 1120
intro 1121
dne 1122
mp 159 1117 1123
intro 1124
= 330 5
imp 1126 89
all 1127
imp 1128 89
* 1 107
+ 1130 17
= 1131 495
imp 1132 89
imp 1129 1133
imp 1134 89
subst 1135 309 179 413 413
mp 937 1125 1136
intro 1137
mp 928 413 413
intro 1139
intro 1140
mp 930 413 1141
intro 1142
dne 1143
mp 928 1138 1144
intro 1145
mp 925 413 413
intro 1147
intro 1148
mp 930 413 1149
intro 1150
dne 1151
mp 925 1146 1152
intro 1153
= 991 5
imp 1155 89
all 1156
imp 1157 89
* 1 309
+ 1159 122
= 1160 495
imp 1161 89
imp 1158 1162
imp 1163 89
subst 1164 309 179 413 413
mp 931 1154 1165
mp 921 413 1166
intro 1167
gen 1168
mp 884 917 1169
intro 1170
dne 1171
intro 1172
intro 1173
gen 1174
gen 1175
gen 1176
gen 1177
gen 1178
gen 1179
mp 363 881 1180
intro 1181
* 310 17
+ 1183 122
s 1184
+ 1185 1
= 1186 1184
imp 1187 89
all 1188
imp 1189 89
spec 167 316 413
* 310 5
+ 1192 107
+ 1193 1
= 1194 1184
imp 1195 89
all 1196
imp 1197 89
= 1186 1193
imp 1199 89
all 1200
imp 1201 89
* 1046 107
+ 1203 309
s 1204
+ 1205 1
* 1046 17
+ 1207 122
= 1206 1208
imp 1209 89
all 1210
imp 1211 89
+ 1208 1
= 1213 5
imp 1214 89
all 1215
imp 1216 89
= 1206 5
imp 1218 89
all 1219
imp 1220 89
imp 1217 1221
imp 1212 1222
* 1060 122
+ 1224 459
s 1225
+ 1226 1
= 1227 17
imp 1228 89
all 1229
imp 1230 89
= 1227 5
imp 1232 89
all 1233
imp 1234 89
imp 103 1235
imp 1231 1236
all 1237
s 316
spec 120 1239 413
spec 1238 319 1240
spec 1223 316 1241
+ 1183 310
+ 1243 1
= 1244 1193
imp 1245 89
all 1246
imp 1247 89
= 1186 1243
imp 1249 89
all 1250
imp 1251 89
+ 1203 1046
= 1206 1253
imp 1254 89
all 1255
imp 1256 89
+ 1253 1
= 1258 5
imp 1259 89
all 1260
imp 1261 89
imp 1262 1221
imp 1257 1263
+ 315 307
spec 1238 1265 1240
spec 1264 319 1266
+ 1183 307
+ 1268 1
= 1269 1243
imp 1270 89
all 1271
imp 1272 89
= 1186 1268
imp 1274 89
all 1275
imp 1276 89
+ 1203 310
= 1206 1278
imp 1279 89
all 1280
imp 1281 89
+ 1278 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 1221
imp 1282 1288
+ 315 214
spec 1238 1290 1240
spec 1289 1265 1291
= 1239 1290
= 1185 1
imp 1294 1221
spec 105 1239 413
spec 1295 1290 1296
= 1 1268
addS 315 107
law 1299
refl 1290
law 1301
subst 1298 1290 1239 1300 1302
mp 1293 1297 1303
mp 1277 1292 1304
+ 1183 1
= 1306 1183
imp 1307 89
all 1308
imp 1309 89
+ 1203 1
= 1311 1203
imp 1312 89
all 1313
imp 1314 89
+ 1203 5
= 1283 1316
imp 1317 89
all 1318
imp 1319 89
imp 1158 1320
imp 1315 1321
+ 1224 1
= 1323 1224
imp 1324 89
all 1325
imp 1326 89
+ 1224 17
+ 1328 1
+ 1224 5
= 1329 1330
imp 1331 89
all 1332
imp 1333 89
imp 103 1334
imp 1327 1335
all 1336
s 724
* 1338 309
+ 1339 1
= 1340 107
imp 1341 89
all 1342
imp 1343 89
+ 1339 17
+ 1345 1
= 1346 130
imp 1347 89
all 1348
imp 1349 89
imp 103 1350
imp 1344 1351
all 1352
all 1353
spec 139 315 413
spec 1354 315 1355
spec 1337 214 1356
spec 1322 307 1357
spec 92 315 413
mp 1310 1358 1359
mp 314 1360 413
mp 1273 1305 1361
mp 1252 1267 1362
+ 1192 1
= 1364 1193
imp 1365 89
all 1366
imp 1367 89
= 1244 1192
imp 1369 89
all 1370
imp 1371 89
= 1258 1207
imp 1373 89
all 1374
imp 1375 89
+ 1207 1
= 1377 5
imp 1378 89
all 1379
imp 1380 89
imp 1381 1262
imp 1376 1382
+ 1224 1060
+ 1384 1
= 1385 17
imp 1386 89
all 1387
imp 1388 89
= 1385 5
imp 1390 89
all 1391
imp 1392 89
imp 103 1393
imp 1389 1394
all 1395
spec 120 1265 413
spec 1396 318 1397
spec 1383 319 1398
* 310 154
+ 1400 1
= 1401 1192
imp 1402 89
all 1403
imp 1404 89
= 1244 1400
imp 1406 89
all 1407
imp 1408 89
* 1046 214
= 1258 1410
imp 1411 89
all 1412
imp 1413 89
+ 1410 1
= 1415 5
imp 1416 89
all 1417
imp 1418 89
imp 1419 1262
imp 1414 1420
* 307 6
spec 1396 1422 1397
spec 1421 318 1423
= 1265 1422
= 1243 1
imp 1426 1262
spec 105 1265 413
spec 1427 1422 1428
= 1 1400
mulS 307 5
law 1431
refl 1422
law 1433
subst 1430 1422 1265 1432 1434
mp 1425 1429 1435
mp 1409 1424 1436
= 991 310
imp 1438 89
all 1439
imp 1440 89
= 1047 1046
imp 1442 89
all 1443
imp 1444 89
* 1046 5
= 1415 1446
imp 1447 89
all 1448
imp 1449 89
imp 1129 1450
imp 1445 1451
= 1061 1060
imp 1453 89
all 1454
imp 1455 89
* 1060 17
+ 1457 1
* 1060 5
= 1458 1459
imp 1460 89
all 1461
imp 1462 89
imp 103 1463
imp 1456 1464
all 1465
+ 1338 1
= 1467 107
imp 1468 89
all 1469
imp 1470 89
* 1338 17
+ 1472 1
= 1473 143
imp 1474 89
all 1475
imp 1476 89
imp 103 1477
imp 1471 1478
all 1479
all 1480
spec 152 307 413
spec 1481 307 1482
spec 1466 6 1483
spec 1452 1 1484
spec 92 307 413
mp 1441 1485 1486
mp 172 1487 413
mp 1405 1437 1488
mp 1372 1399 1489
= 319 319
spec 1366 17 413
refl 319
law 1493
mp 1491 1492 1494
intro 1495
mp 1368 1490 1496
mp 1248 1363 1497
mp 1202 1242 1498
= 319 316
= 1193 1
imp 1501 1217
spec 105 319 413
spec 1502 316 1503
= 1 1184
refl 316
law 1506
subst 1505 316 309 413 1507
subst 1501 309 316 1508 413
mp 1500 1504 1509
mp 1198 1499 1510
mp 1190 1191 1511
intro 1512
imp 190 89
spec 305 1 413
spec 304 5 1515
mp 1514 1516 413
mp 172 1513 1517
intro 1518
dne 1519
intro 1520
intro 1521
intro 1522
gen 1523
gen 1524
gen 1525
gen 1526
gen 1527
gen 1528
mp 329 1182 1529
intro 1530
= 1 5
imp 1532 89
spec 196 1 413
spec 195 5 1534
imp 116 89
= 8 107
imp 1537 89
all 1538
imp 1539 89
imp 1536 1540
spec 192 5 413
spec 1541 1 1542
mp 186 1543 413
mp 190 1535 1544
imp 352 116
spec 105 5 413
spec 1546 1 1547
refl 1
law 1549
subst 1532 1 5 413 1550
mp 99 1548 1551
mp 103 413 1552
intro 1553
mp 1533 1545 1554
intro 1555
gen 1556
gen 1557
mp 306 1531 1558
intro 1559
= 237 122
imp 1561 89
imp 236 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 206 1570
spec 249 5 413
spec 1571 1 1572
spec 573 1 574
spec 97 1 413
mp 97 1574 1575
subst 177 0 1 413 579
mp 177 413 1577
intro 1578
mp 571 1576 1579
mp 206 1573 1580
imp 396 89
imp 450 89
all 1583
imp 1584 89
spec 1583 1 413
imp 374 450
imp 350 491
all 1588
imp 554 519
all 1590
all 1591
spec 274 107 413
spec 1592 17 1593
spec 1589 5 1594
spec 1587 1 1595
mp 241 1596 413
mp 270 1586 1597
intro 1598
mp 1585 413 1599
intro 1600
gen 1601
mp 243 413 1602
intro 1603
dne 1604
mp 1582 413 1605
intro 1606
gen 1607
mp 246 1581 1608
intro 1609
dne 1610
mp 301 413 1611
intro 1612
= 5 5
imp 177 1614
+ 59 17
= 1616 17
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 172 1621
imp 1622 89
imp 206 1623
imp 1624 89
imp 1615 1625
imp 1626 89
spec 299 5 413
refl 5
law 1629
intro 1630
mp 1615 413 1631
imp 206 571
spec 175 0 413
spec 1633 1 1634
mp 206 1635 413
subst 1532 1 0 413 1550
mp 570 1636 1637
intro 1638
dne 1639
intro 1640
mp 1624 1632 1641
intro 1642
mp 1627 1628 1643
intro 1644
mp 301 413 1645
intro 1646
mp 178 1613 1647
intro 1648
dne 1649
gen 1650
gen 1651
mp 303 1560 1652
intro 1653
spec 1633 17 1634
= 202 154
imp 1656 89
all 1657
imp 1658 89
imp 172 206
imp 1659 1660
spec 902 179 903
spec 1661 17 1662
spec 906 1 907
mp 97 1664 1575
mp 212 1663 1665
mp 236 413 413
intro 1667
intro 1668
mp 240 413 1669
intro 1670
dne 1671
mp 236 1666 1672
mp 257 1655 1673
refl 17
law 1675
subst 252 17 0 413 1676
mp 564 1674 1677
intro 1678
dne 1679
intro 1680
mp 253 413 1681
mp 236 413 1672
spec 261 5 413
mp 240 413 589
intro 1685
dne 1686
mp 238 1684 1687
intro 1688
mp 263 1683 1689
intro 1690
intro 1691
mp 267 1682 1692
intro 1693
intro 1694
gen 1695
gen 1696
gen 1697
gen 1698
mp 275 1654 1699
intro 1700
spec 207 1 413
mp 206 1702 413
+ 143 1
= 1704 122
imp 1705 89
imp 368 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 237 309
imp 1715 89
imp 236 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
subst 277 5 179 413 1630
= 7 154
imp 1726 89
all 1727
imp 1728 89
+ 984 5
= 1730 122
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1729 1735
imp 1736 89
imp 1737 89
all 1738
spec 231 1 413
spec 230 17 1740
= 7 307
imp 1742 89
all 1743
imp 1744 89
+ 996 1
= 1746 309
imp 1747 89
imp 1745 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
= 7 310
imp 1757 89
all 1758
imp 1759 89
+ 315 1
= 1761 459
imp 1762 89
imp 1760 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
spec 1769 1 413
= 155 214
imp 1773 89
all 1774
imp 1775 89
imp 1776 1732
imp 1777 89
spec 1751 5 413
mp 1776 413 413
mp 1731 1780 413
intro 1781
mp 1778 1779 1782
intro 1783
mp 1753 1772 1784
intro 1785
mp 1771 413 1786
intro 1787
gen 1788
mp 1733 413 1789
intro 1790
dne 1791
intro 1792
mp 1734 413 413
intro 1794
intro 1795
mp 1736 413 1796
intro 1797
dne 1798
mp 1734 1793 1799
intro 1800
mp 1729 413 413
intro 1802
intro 1803
mp 1736 413 1804
intro 1805
dne 1806
mp 1729 1801 1807
intro 1808
mp 1737 1809 413
mp 1756 413 1810
intro 1811
gen 1812
mp 1739 1741 1813
intro 1814
dne 1815
subst 1724 179 5 1725 1816
mp 1714 413 1817
intro 1818
gen 1819
mp 182 1703 1820
intro 1821
dne 1822
intro 1823
gen 1824
gen 1825
mp 250 1701 1826
intro 1827
= 220 154
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 218 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 230 1838
all 1839
= 1730 0
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1729 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
ind 230
+ 58 0
= 1852 0
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 212 1857
imp 1858 89
spec 1848 0 413
spec 212 1 413
mp 212 413 1861
* 179 0
+ 1863 0
= 1864 0
spec 1854 0 413
* 6 0
+ 1867 0
= 1868 1
mul0 179
law 1870
add0 1863
law 1872
subst 1869 1863 0 1871 1873
mp 1865 1866 1874
intro 1875
mp 1856 1862 1876
intro 1877
mp 1859 1860 1878
intro 1879
mp 1850 1851 1880
+ 318 5
= 1882 214
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1745 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
mp 224 413 413
intro 1893
intro 1894
mp 226 413 1895
intro 1896
dne 1897
* 310 1
+ 1899 5
= 1900 307
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1760 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
= 6 214
imp 1911 89
s 154
+ 1913 1
= 1914 307
imp 1915 89
all 1916
imp 1917 89
+ 318 154
= 1919 214
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
spec 1908 6 413
= 155 307
imp 1928 89
all 1929
imp 1930 89
= 154 1
imp 1932 89
s 214
+ 1934 1
= 1935 5
imp 1936 89
all 1937
imp 1938 89
imp 1933 1939
imp 1129 1940
spec 196 6 413
spec 1941 214 1942
mp 1931 1943 413
mp 1912 1944 413
mp 1918 413 1945
+ 219 6
= 1947 154
spec 1921 1 413
+ 315 154
= 1950 1
s 220
+ 315 17
s 1953
= 1954 179
refl 1952
law 1956
subst 1955 220 17 413 1957
addS 219 5
law 1959
subst 1951 1952 154 1958 1960
mp 1948 1949 1961
intro 1962
mp 1923 1946 1963
intro 1964
mp 1926 1927 1965
intro 1966
mp 1910 413 1967
intro 1968
+ 318 0
= 1970 214
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 893 1975
imp 1976 89
spec 1908 0 413
spec 212 107 413
mp 893 413 1979
* 214 179
+ 1981 0
= 1982 154
spec 1972 179 413
+ 1422 0
= 1985 1
+ 219 214
= 1265 1
+ 64 1
+ 64 154
= 1989 1990
= 1 307
= 1 154
refl 6
law 1994
subst 1993 6 214 413 1995
refl 214
law 1997
subst 1992 214 6 1996 1998
+ 58 6
refl 2000
law 2001
subst 1991 6 214 1999 2002
subst 1988 1947 154 1961 2003
mulS 214 1
law 2005
add0 1981
law 2007
subst 1986 1981 1987 2006 2008
subst 1986 1987 154 2004 2009
mp 1983 1984 2010
intro 2011
mp 1974 1980 2012
intro 2013
mp 1977 1978 2014
intro 2015
mp 1910 413 2016
intro 2017
mp 1912 1969 2018
intro 2019
dne 2020
mp 1910 413 2021
intro 2022
gen 2023
mp 223 1898 2024
intro 2025
dne 2026
intro 2027
mp 218 413 413
intro 2029
intro 2030
mp 226 413 2031
intro 2032
dne 2033
mp 218 2028 2034
mp 1892 413 2035
intro 2036
gen 2037
mp 229 413 2038
intro 2039
dne 2040
intro 2041
gen 2042
mp 1840 1881 2043
gen 2044
mp 232 1828 2045
intro 2046
gen 1665
mp 213 2047 2048
intro 2049
spec 184 1 413
mp 178 2051 1639
intro 2052
gen 2053
mp 208 2050 2054
intro 2055
= 155 17
imp 2057 89
all 2058
imp 2059 89
spec 167 5 413
= 330 17
imp 2062 89
all 2063
imp 2064 89
imp 103 1129
imp 2065 2066
= 308 17
imp 2068 89
all 2069
imp 2070 89
imp 103 897
imp 2071 2072
all 2073
spec 120 6 413
spec 2074 1 2075
spec 2067 5 2076
imp 353 1129
imp 116 2078
spec 196 5 413
spec 2079 1 2080
mp 103 2081 413
mp 173 2082 413
mp 172 2077 2083
mp 190 2084 413
mp 2060 2061 2085
intro 2086
dne 2087
intro 2088
intro 2089
gen 2090
gen 2091
mp 201 2056 2092
intro 2093
mp 178 2051 413
= 308 107
imp 2096 89
all 2097
imp 2098 89
spec 2097 1 413
+ 307 5
= 2101 1
= 1 128
refl 130
law 2104
subst 2103 130 17 413 2105
subst 252 17 130 2106 1676
= 2101 123
+ 1 107
+ 51 2109
+ 107 179
+ 122 6
= 1 2112
= 2112 1
+ 107 202
+ 51 5
+ 122 2116
= 2117 1
+ 51 108
+ 122 5
+ 51 2120
= 2121 202
= 123 1083
spec 15 107 413
spec 2123 1 2124
refl 2119
law 2126
subst 2122 108 2109 2125 2127
+ 122 202
+ 51 123
= 2129 2130
+ 309 8
+ 5 942
= 2132 2133
all 2134
spec 34 107 413
spec 2135 51 2136
spec 2131 1 2137
subst 2118 2119 2110 2128 2138
= 2112 123
= 6 1
+ 1 51
spec 15 1 413
spec 14 51 2143
+ 5 51
= 1 2145
= 2145 1
+ 1 0
s 2148
+ 5 0
s 2150
= 2151 179
add0 1
law 2153
refl 2149
law 2155
subst 2152 2148 1 2154 2156
addS 1 0
law 2158
subst 2147 2149 179 2157 2159
refl 2142
law 2161
subst 2146 2142 179 2160 2162
subst 2141 2142 202 2144 2163
refl 2111
law 2165
subst 2140 179 202 2164 2166
subst 2114 2115 2110 2139 2167
subst 2113 2111 2110 2168 2166
+ 51 107
+ 2170 1
+ 51 122
+ 2172 5
= 2173 1
+ 2172 1
= 2175 2130
+ 2116 1
+ 51 8
= 2177 2178
all 2179
spec 23 51 413
spec 2180 107 2181
spec 2176 1 2182
subst 2174 2119 2110 2128 2183
= 2101 13
= 307 1
+ 107 51
spec 2123 51 2124
+ 122 51
= 1 2189
= 2189 1
+ 107 0
s 2192
+ 122 0
s 2194
= 2195 179
add0 107
law 2197
refl 2193
law 2199
subst 2196 2192 107 2198 2200
addS 107 0
law 2202
subst 2191 2193 214 2201 2203
refl 2187
law 2205
subst 2190 2187 214 2204 2206
subst 2186 2187 2170 2188 2207
refl 330
law 2209
subst 2185 214 2170 2208 2210
subst 2102 2171 2110 2184 2211
subst 2102 2110 2111 2169 2212
subst 2108 179 5 1725 2213
subst 2102 130 17 2107 2214
mp 2062 2100 2215
intro 2216
mp 2099 413 2217
intro 2218
gen 2219
mp 182 2095 2220
intro 2221
dne 2222
mp 2065 413 2223
intro 2224
= 107 108
= 1 2192
+ 17 0
add0 17
law 2229
refl 2228
law 2231
subst 2227 2228 17 2230 2232
subst 2226 0 1 1637 2233
subst 664 25 5 413 2234
mp 37 413 2235
intro 2236
dne 2237
mp 2065 413 2238
intro 2239
mp 178 2225 2240
intro 2241
dne 2242
mp 2065 413 2243
intro 2244
gen 2245
mp 102 413 2246
intro 2247
dne 2248
intro 2249
intro 2250
gen 2251
gen 2252
mp 197 2094 2253
intro 2254
imp 172 89
= 8 154
imp 2257 89
all 2258
imp 2259 89
imp 2256 2260
all 2261
imp 192 2262
all 2263
imp 97 89
= 8 0
imp 2266 89
all 2267
imp 2268 89
imp 2265 2269
all 2270
ind 192
mp 97 413 1575
intro 2273
dne 2274
intro 2275
gen 2276
mp 2271 2272 2277
= 25 214
imp 2279 89
all 2280
imp 2281 89
= 8 307
imp 2283 89
all 2284
imp 2285 89
spec 161 1 413
spec 160 17 2287
= 123 5
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2293 973
spec 2294 1 413
imp 2292 925
spec 161 17 413
spec 2296 1 2297
mp 116 2298 413
subst 897 179 5 1725 2299
mp 2065 413 2300
intro 2301
mp 1536 2295 2302
mp 1540 2288 2303
subst 2286 179 5 1725 2304
mp 2282 413 2305
intro 2306
gen 2307
mp 182 2095 2308
intro 2309
dne 2310
mp 2260 413 2311
intro 2312
= 8 214
imp 2314 89
all 2315
imp 2316 89
spec 97 6 413
subst 2317 0 1 1637 2318
mp 2260 413 2319
intro 2320
mp 178 2313 2321
intro 2322
dne 2323
intro 2324
gen 2325
intro 2326
gen 2327
mp 2264 2278 2328
mp 193 2255 2329
intro 2330
= 179 0
imp 2332 89
= 6 179
imp 2334 89
all 2335
imp 2336 89
imp 2333 2337
imp 184 2338
all 2339
= 0 0
imp 2341 89
= 0 179
imp 2343 89
all 2344
imp 2345 89
imp 2342 2346
ind 184
mp 2341 413 579
intro 2349
dne 2350
intro 2351
mp 2347 2348 2352
= 179 179
spec 2335 1 413
refl 179
law 2356
mp 2354 2355 2357
intro 2358
intro 2359
intro 2360
gen 2361
mp 2340 2353 2362
mp 185 2331 2363
intro 2364
mp 172 2077 413
spec 105 1 413
spec 104 5 2367
subst 277 5 1 413 1630
mp 1532 2368 2369
mp 190 2366 2370
mp 2060 2061 2371
intro 2372
intro 2373
gen 2374
gen 2375
mp 176 2365 2376
intro 2377
nz 1
law 2379
+ 5 179
= 2381 2150
+ 1 6
= 2383 2148
= 6 0
imp 2384 2385
+ 1 154
= 2387 13
= 154 5
imp 2388 2389
all 2390
spec 46 179 413
spec 2391 0 2392
spec 2386 5 2393
+ 17 6
= 2395 1
+ 154 5
= 2397 1
= 1 2228
add0 5
law 2400
refl 2150
law 2402
subst 2399 2150 5 2401 2403
subst 2398 5 2150 2404 413
+ 51 13
= 1 2397
+ 51 17
+ 2408 5
= 2409 1
+ 51 18
= 2411 202
= 25 42
spec 15 5 413
spec 2413 1 2414
refl 2178
law 2416
subst 2412 8 13 2415 2417
+ 2408 1
+ 51 25
= 2419 2420
spec 2180 5 2181
spec 2421 1 2422
subst 2410 2178 2406 2418 2423
= 2397 13
spec 2413 51 2414
+ 17 51
= 1 2427
= 2427 1
s 2228
= 2430 179
refl 2151
law 2432
subst 2431 2150 5 2401 2433
addS 5 0
law 2435
subst 2429 2151 6 2434 2436
refl 2145
law 2438
subst 2428 2145 6 2437 2439
subst 1932 2145 2116 2426 2440
refl 7
law 2442
subst 2425 6 2116 2441 2443
subst 2398 2177 2406 2424 2444
subst 2407 7 2406 2445 2443
+ 5 202
+ 17 2116
= 2448 1
+ 17 202
= 2450 2420
+ 107 8
+ 5 108
= 2452 2453
all 2454
spec 34 5 413
spec 2455 51 2456
spec 2451 1 2457
subst 2449 2178 2406 2418 2458
= 2395 25
refl 2381
law 2461
subst 2460 179 202 2164 2462
subst 2396 2447 2406 2459 2463
subst 2396 2406 7 2446 2464
subst 2396 7 2150 2405 2465
mp 2382 2394 2466
mp 2332 2380 2467
mp 89 413 2468
intro 2469
gen 2470
mp 165 413 2471
intro 2472
dne 2473
intro 2474
gen 2475
mp 168 2378 2476
intro 2477
spec 962 1 413
+ 214 5
= 2480 179
= 1 130
refl 25
law 2483
subst 2482 25 5 413 2484
subst 277 5 25 2485 1630
= 2480 1
+ 51 42
s 25
s 130
= 1 2490
= 2490 1
+ 42 51
+ 5 107
+ 2494 51
= 2495 1
+ 1 2408
= 2447 2178
spec 34 1 413
spec 33 51 2499
spec 2498 17 2500
+ 1 2427
+ 5 2187
= 2503 8
= 108 2109
spec 15 17 413
spec 2505 51 2506
refl 2502
law 2508
subst 2504 2427 2408 2507 2509
+ 2494 1
= 2511 2453
spec 23 1 413
spec 22 17 2513
spec 2512 51 2514
subst 2496 2502 2497 2510 2515
subst 2496 2497 2488 2501 2516
s 42
= 1 2495
+ 42 0
s 2520
+ 2494 0
s 2522
= 2523 179
add0 42
law 2525
refl 2521
law 2527
subst 2524 2520 42 2526 2528
addS 42 0
law 2530
subst 2496 2521 2518 2529 2531
refl 2493
law 2533
subst 2519 2493 2518 2532 2534
= 2490 179
spec 2505 1 2506
refl 2489
law 2538
subst 2536 25 42 2537 2539
subst 2492 2518 2493 2535 2540
subst 2492 2493 2488 2517 2541
subst 2491 2489 2488 2542 2539
+ 2170 5
= 2544 1
+ 51 130
= 2546 202
refl 2420
law 2548
subst 2547 25 42 2537 2549
= 2171 2119
spec 2180 17 2181
spec 2551 1 2552
subst 2545 2420 2488 2550 2553
= 2480 13
= 214 1
= 1 2187
= 2187 1
= 2193 179
refl 2430
law 2560
subst 2559 2228 17 2230 2561
addS 17 0
law 2563
subst 2558 2430 154 2562 2564
refl 2427
law 2566
subst 2557 2427 154 2565 2567
subst 2556 2427 2408 2507 2568
refl 155
law 2570
subst 2555 154 2408 2569 2571
subst 2487 2419 2488 2554 2572
subst 2487 2488 2489 2543 2573
subst 2481 25 5 2486 2574
mp 156 2479 2575
intro 2576
mp 964 413 2577
intro 2578
gen 2579
mp 102 413 2580
intro 2581
dne 2582
intro 2583
gen 2584
gen 2585
mp 162 2478 2586
intro 2587
* 309 107
+ 2589 1
= 2590 141
imp 2591 89
all 2592
imp 2593 89
* 459 122
+ 2595 1
= 2596 2589
imp 2597 89
all 2598
imp 2599 89
* 5 107
+ 2601 438
+ 2589 2602
= 2603 141
spec 2598 2602 413
* 17 122
+ 2606 64
+ 2595 2607
= 2608 1130
+ 309 5
+ 459 17
= 1 2611
refl 2610
law 2613
subst 2612 2610 122 413 2614
subst 477 122 2610 2615 1097
* 2611 5
+ 2606 2617
+ 2595 2618
* 2611 1
= 2619 2620
= 1 2120
refl 108
law 2623
subst 2622 108 17 413 2624
subst 252 17 108 2625 1676
= 2619 1
* 107 309
+ 2601 2628
+ 1159 2629
+ 64 2630
* 2610 108
* 2611 2120
= 1 2633
= 2633 1
+ 5 309
* 2636 2109
+ 17 459
+ 5 122
* 2638 2639
= 2640 1
+ 64 2601
+ 1159 2628
+ 2642 2643
* 5 17
+ 2645 2606
* 5 459
* 122 459
+ 2647 2648
+ 2646 2649
= 2650 1
+ 2601 2643
+ 64 2652
+ 2606 2649
+ 2645 2654
+ 2645 1
= 2655 2656
+ 2647 1
+ 2606 2658
+ 2606 1
+ 2647 2660
= 2659 2661
+ 2628 8
+ 2628 1
+ 5 2664
= 2663 2665
all 2666
spec 34 2601 413
spec 2667 1159 2668
spec 2662 2628 2669
refl 2653
law 2671
subst 2657 2652 2630 2670 2672
+ 2646 1
+ 2645 2660
= 2674 2675
* 17 107
+ 2677 5
+ 2678 1
+ 2677 8
= 2679 2680
all 2681
spec 23 64 413
spec 2682 2601 2683
spec 2676 2643 2684
subst 2651 2653 2631 2673 2685
* 5 2109
* 309 2109
+ 2687 2688
* 17 2639
* 459 2639
+ 2690 2691
= 2692 1
+ 2642 2688
+ 2646 2691
= 2695 2674
= 2691 1
+ 479 2589
+ 711 2595
= 2699 1
+ 1159 2589
+ 2647 2595
= 2702 2658
* 459 1
* 1 459
= 2704 2705
spec 66 309 413
spec 2706 107 2707
refl 2701
law 2709
subst 2703 2589 2628 2708 2710
+ 1 2595
= 2699 2712
spec 2706 1 2707
refl 2698
law 2715
subst 2713 479 1159 2714 2716
subst 2700 2701 2643 2711 2717
* 459 8
+ 711 2704
= 2719 2720
* 495 8
* 495 1
+ 739 2723
= 2722 2724
all 2725
spec 74 309 413
spec 2726 1 2727
spec 2721 107 2728
subst 2697 2698 2643 2718 2729
refl 2694
law 2731
subst 2696 2688 2643 2730 2732
+ 1 2691
= 2692 2734
= 2690 1
+ 59 2601
+ 69 2606
+ 1 2606
= 2738 2739
= 70 609
spec 66 5 413
spec 2741 1 2742
refl 2737
law 2744
subst 2740 59 64 2743 2745
* 107 8
+ 143 258
= 2747 2748
all 2749
spec 74 5 413
spec 2750 1 2751
spec 72 107 2752
subst 2736 2737 2642 2746 2753
refl 2689
law 2755
subst 2735 2687 2642 2754 2756
subst 2693 2694 2644 2733 2757
* 2638 1
+ 70 2704
= 2759 2760
* 130 1
+ 258 59
= 2762 2763
all 2764
spec 80 5 413
spec 2765 309 2766
spec 2761 2109 2767
subst 2641 2689 2644 2758 2768
subst 2641 2644 2631 2686 2769
* 2636 108
* 2638 2120
= 2772 2759
refl 2771
law 2774
subst 2773 108 2109 2125 2775
* 1 2120
= 2633 2777
+ 1 459
= 947 2779
spec 15 309 413
spec 2780 5 2781
refl 2632
law 2783
subst 2778 2610 2636 2782 2784
subst 2635 2771 2637 2776 2785
subst 2635 2637 2631 2770 2786
subst 2634 2632 2631 2787 2784
+ 1159 2601
+ 64 2789
+ 2628 2790
+ 2647 2606
+ 2645 2792
+ 2648 2793
= 2794 1
+ 2628 2789
+ 64 2796
+ 2648 2792
+ 2645 2798
= 2799 2656
= 2798 1
+ 2628 2601
+ 1159 2802
+ 2648 2606
+ 2647 2804
= 2805 2658
+ 2648 1
+ 1 2648
= 2807 2808
spec 15 2628 413
spec 2809 2601 2810
refl 2803
law 2812
subst 2806 2802 2629 2811 2813
+ 2648 2658
+ 2647 2807
= 2815 2816
* 309 495
+ 2818 8
+ 2818 1
+ 5 2820
= 2819 2821
all 2822
spec 34 2628 413
spec 2823 1159 2824
spec 2817 2601 2825
subst 2801 2803 2630 2814 2826
refl 2797
law 2828
subst 2800 2796 2630 2827 2829
+ 2648 2656
+ 2645 2807
= 2831 2832
spec 2823 64 2824
spec 2833 2789 2834
subst 2795 2797 2631 2830 2835
* 2610 1
+ 2601 2837
+ 2628 2838
+ 2648 2618
= 2840 2807
= 2618 1
+ 64 1159
+ 2601 2843
+ 2645 2647
+ 2606 2845
= 2846 1
+ 2601 1159
+ 64 2848
+ 2606 2647
+ 2645 2850
= 2851 2656
= 2660 2739
spec 15 2601 413
spec 2853 1159 2854
refl 2849
law 2856
subst 2852 2848 2789 2855 2857
+ 2606 2656
= 2859 2675
spec 2667 64 2668
spec 2860 1159 2861
subst 2847 2849 2790 2858 2862
= 2618 2660
= 2617 1
* 2636 1
* 2638 5
= 2867 1
+ 59 479
+ 69 711
= 2870 1
+ 64 479
+ 2645 711
= 2873 2656
refl 2872
law 2875
subst 2874 479 1159 2714 2876
+ 1 711
= 2870 2878
refl 2869
law 2880
subst 2879 59 64 2743 2881
subst 2871 2872 2843 2877 2882
spec 2761 1 2767
subst 2868 2869 2843 2883 2884
= 2617 64
refl 2837
law 2887
subst 2886 2610 2636 2782 2888
subst 2865 2866 2843 2885 2889
refl 2838
law 2891
subst 2864 2837 2843 2890 2892
subst 2842 2844 2790 2863 2893
refl 2839
law 2895
subst 2841 2838 2790 2894 2896
+ 1 2618
= 2619 2898
+ 2589 2838
refl 2900
law 2901
subst 2899 2589 2628 2708 2902
subst 2627 2839 2791 2897 2903
subst 2627 2791 2631 2836 2904
subst 2627 2631 2632 2788 2905
subst 2621 108 17 2626 2906
subst 2609 2610 122 2616 2907
mp 2604 2605 2908
intro 2909
mp 2600 413 2910
intro 2911
gen 2912
mp 111 413 2913
intro 2914
dne 2915
mp 2594 413 2916
intro 2917
gen 2918
mp 126 413 2919
intro 2920
dne 2921
intro 2922
intro 2923
gen 2924
gen 2925
gen 2926
gen 2927
mp 153 2588 2928
intro 2929
+ 309 107
+ 2931 1
= 2932 128
imp 2933 89
all 2934
imp 2935 89
+ 459 122
+ 2937 1
= 2938 2931
imp 2939 89
all 2940
imp 2941 89
+ 2931 8
= 2943 128
spec 2940 8 413
+ 2937 18
= 2946 2109
+ 2611 1
= 2946 2948
= 2946 1
+ 107 309
+ 5 2951
+ 1 2952
+ 2610 108
+ 2611 2120
= 1 2955
= 2955 1
+ 2636 2109
+ 2638 2639
= 2959 1
+ 1 2951
+ 5 2961
spec 2455 1 2456
spec 32 2951 2963
+ 309 2109
+ 5 2965
+ 459 2639
+ 17 2967
= 2968 25
= 2967 1
+ 1 2931
+ 5 2937
= 2972 8
spec 2780 107 2781
refl 2971
law 2975
subst 2973 2931 2951 2974 2976
+ 459 8
+ 5 947
= 2978 2979
+ 495 8
+ 495 1
+ 5 2982
= 2981 2983
all 2984
spec 34 309 413
spec 2985 1 2986
spec 2980 107 2987
subst 2970 2971 2961 2977 2988
refl 2966
law 2990
subst 2969 2965 2961 2989 2991
+ 2638 1
+ 17 947
= 2993 2994
+ 130 1
= 2996 2452
all 2997
spec 23 5 413
spec 2998 309 2999
spec 2995 2109 3000
subst 2960 2966 2962 2992 3001
subst 2960 2962 2953 2964 3002
+ 2636 108
+ 2638 2120
= 3005 2993
refl 3004
law 3007
subst 3006 108 2109 2125 3008
+ 1 2120
= 2955 3010
refl 2954
law 3012
subst 3011 2610 2636 2782 3013
subst 2957 3004 2958 3009 3014
subst 2957 2958 2953 3003 3015
subst 2956 2954 2953 3016 3013
+ 2951 13
+ 122 459
+ 5 17
+ 3019 3020
= 3021 1
+ 1 2636
+ 107 3023
+ 5 2638
+ 122 3025
= 3026 1
+ 107 2636
+ 1 3028
+ 122 2638
+ 5 3030
= 3031 8
+ 122 25
+ 17 123
= 3033 3034
spec 2135 5 2136
spec 3035 309 3036
refl 3029
law 3038
subst 3032 3028 2952 3037 3039
+ 122 8
+ 5 123
= 3041 3042
spec 2135 1 2136
spec 3043 2636 3044
subst 3027 3029 2953 3040 3045
+ 309 13
+ 107 3047
+ 459 3020
+ 122 3049
= 3050 123
= 3049 1
+ 1 2610
+ 5 2611
= 3054 8
refl 3053
law 3056
subst 3055 2610 2636 2782 3057
spec 2980 5 2987
subst 3052 3053 3023 3058 3059
refl 3048
law 3061
subst 3051 3047 3023 3060 3062
+ 3019 1
+ 122 947
= 3064 3065
+ 2610 1
= 3067 2132
all 3068
spec 23 107 413
spec 3069 309 3070
spec 3066 13 3071
subst 3022 3048 3024 3063 3072
subst 3022 3024 2953 3046 3073
+ 2951 8
+ 3019 18
= 3076 3064
refl 3075
law 3078
subst 3077 8 13 2415 3079
+ 1 18
= 2946 3081
refl 2943
law 3083
subst 3082 2931 2951 2974 3084
subst 2950 3075 3018 3080 3085
subst 2950 3018 2953 3074 3086
subst 2950 2953 2954 3017 3087
subst 2949 108 17 2626 3088
subst 2947 2610 122 2616 3089
mp 2944 2945 3090
intro 3091
mp 2942 413 3092
intro 3093
gen 3094
mp 111 413 3095
intro 3096
dne 3097
mp 2936 413 3098
intro 3099
gen 3100
mp 126 413 3101
intro 3102
dne 3103
intro 3104
intro 3105
gen 3106
gen 3107
gen 3108
gen 3109
mp 140 2930 3110
intro 3111
= 123 17
imp 3113 89
all 3114
imp 3115 89
= 3041 17
spec 944 8 413
+ 309 18
= 3119 1
= 3119 13
+ 309 17
= 1 3122
refl 2120
law 3124
subst 3123 2120 107 413 3125
refl 107
law 3127
subst 397 107 2120 3126 3128
+ 1 2639
+ 2120 1
+ 3122 5
= 1 3132
= 3132 1
+ 2639 1
+ 17 309
+ 3136 5
= 3137 1
+ 5 1083
spec 32 122 2963
+ 17 2610
= 3141 25
= 942 1086
spec 15 122 413
spec 3143 1 3144
refl 3042
law 3146
subst 3142 123 1083 3145 3147
+ 3136 1
+ 17 942
= 3149 3150
spec 2998 122 2999
spec 3151 1 3152
subst 3138 3042 3139 3148 3153
subst 3138 3139 3130 3140 3154
= 3132 13
spec 3143 5 3144
refl 3131
law 3158
subst 3156 2120 2639 3157 3159
subst 3134 3135 3130 3155 3160
subst 3133 3131 3130 3161 3159
+ 122 13
+ 309 3020
= 3164 1
+ 5 3122
= 3166 8
refl 3010
law 3168
subst 3167 2120 2639 3157 3169
all 2980
spec 34 122 413
spec 3171 1 3172
spec 2134 5 3173
subst 3165 3010 3130 3170 3174
= 3119 942
refl 3041
law 3177
subst 3176 8 13 2415 3178
subst 3120 3163 3130 3175 3179
subst 3120 3130 3131 3162 3180
subst 3121 2120 107 3129 3181
subst 3120 108 17 2626 3182
mp 3117 3118 3183
intro 3184
mp 946 413 3185
intro 3186
gen 3187
mp 111 413 3188
intro 3189
dne 3190
mp 3116 413 3191
intro 3192
gen 3193
mp 111 413 3194
intro 3195
dne 3196
intro 3197
intro 3198
gen 3199
gen 3200
gen 3201
mp 121 3112 3202
intro 3203
= 2150 1
spec 101 0 413
= 2228 1
subst 3207 5 1 413 2401
mp 3205 3206 3208
intro 3209
intro 3210
gen 3211
gen 3212
mp 106 3204 3213
intro 3214
spec 95 1 413
mp 3 3216 604
intro 3217
gen 3218
mp 98 3215 3219
intro 3220
= 2148 1
spec 90 0 413
mp 3222 3223 2154
intro 3224
gen 3225
mp 93 3221 3226
intro 3227
* 69 179
* 5 179
* 17 3230
= 3229 3231
imp 84 3232
all 3233
* 59 0
* 1 0
* 5 3236
= 3235 3237
ind 84
* 69 0
= 3240 1
* 5 0
* 17 0
= 3243 70
= 1 3242
mul0 1
law 3246
refl 3236
law 3248
subst 3245 3236 0 3247 3249
refl 3242
law 3251
subst 3244 0 3236 3250 3252
= 1 3243
mul0 5
law 3255
subst 3254 3242 0 3256 3252
subst 570 3242 3237 3253 3257
mul0 59
law 3259
subst 3241 0 3237 3258 3260
mp 3238 3239 3261
* 369 6
= 3263 1
+ 82 69
* 369 5
+ 3266 369
= 3267 1
+ 83 69
* 107 69
+ 3270 369
= 3271 1
+ 59 5
* 17 3273
+ 69 17
* 107 3275
= 3276 258
* 17 6
= 1 3278
mulS 5 1
law 3280
refl 3230
law 3282
subst 3279 3230 3273 3281 3283
refl 3274
law 3285
subst 3277 3273 3230 3284 3286
= 1 3276
* 107 237
+ 3270 258
= 3289 3290
* 122 8
+ 345 438
= 3292 3293
all 3294
spec 74 17 413
spec 3295 59 3296
spec 3291 5 3297
subst 3288 3274 3269 3298 3286
subst 3272 3274 3231 3287 3299
+ 1 369
= 3267 3301
refl 3265
law 3303
subst 3302 82 83 413 3304
subst 3268 3269 3231 3300 3305
mulS 69 1
law 3307
subst 3264 3265 3231 3306 3308
intro 3309
gen 3310
mp 3234 3262 3311
gen 3312
gen 3313
mp 87 3228 3314
intro 3315
+ 107 17
* 3317 5
= 3318 1
* 1 18
* 5 3317
= 3321 1
+ 609 64
+ 2601 2645
= 3324 1
+ 70 64
+ 143 2645
= 3327 1704
spec 66 1 413
spec 65 5 3329
refl 3326
law 3331
subst 3328 64 59 3330 3332
+ 1 2645
= 3324 3334
spec 65 17 3329
refl 3323
law 3337
subst 3335 609 70 3336 3338
subst 3325 3326 77 3333 3339
* 5 108
+ 2601 59
= 3341 3342
spec 74 1 413
spec 73 17 3344
spec 3343 5 3345
subst 3322 3323 77 3340 3346
* 3317 1
* 1 3317
= 3348 3349
spec 66 18 413
spec 3350 1 3351
subst 3319 3320 77 3347 3352
gen 3353
gen 3354
gen 3355
mp 81 3316 3356
intro 3357
* 17 2381
* 17 179
+ 69 3360
= 3359 3361
imp 72 3362
all 3363
* 5 2148
+ 59 3242
= 3365 3366
ind 72
* 17 2150
= 3369 1
= 69 1
+ 59 0
+ 69 0
= 3373 237
refl 3372
law 3375
subst 3374 0 3242 3257 3376
= 1 3373
add0 59
law 3379
subst 3378 3372 59 3380 3376
subst 3371 3372 3366 3377 3381
= 3369 70
refl 3365
law 3384
subst 3383 2148 1 2154 3385
subst 3370 59 3366 3382 3386
mp 3367 3368 3387
* 107 2395
= 3389 1
* 17 9
s 18
* 107 3392
= 3393 1
+ 68 17
* 107 18
+ 3396 107
= 3397 1
+ 71 17
+ 369 143
+ 3400 107
= 3401 1
+ 70 17
+ 69 3403
+ 143 107
+ 369 3405
= 3406 370
* 107 6
= 1 3408
mulS 17 1
law 3410
refl 3360
law 3412
subst 3409 3360 3403 3411 3413
refl 3404
law 3415
subst 3407 3403 3360 3414 3416
+ 3400 1
+ 369 1704
= 3418 3419
+ 672 1
+ 335 8
= 3421 3422
all 3423
spec 23 69 413
spec 3424 70 3425
spec 3420 17 3426
subst 3402 3404 3361 3417 3427
= 3397 2109
refl 3395
law 3430
subst 3429 68 71 413 3431
subst 3398 3399 3361 3428 3432
mulS 17 8
law 3434
subst 3394 3395 3361 3433 3435
= 3389 258
addS 5 1
law 3438
refl 3359
law 3440
subst 3437 2381 9 3439 3441
subst 3390 3391 3361 3436 3442
intro 3443
gen 3444
mp 3364 3388 3445
gen 3446
gen 3447
mp 75 3358 3448
intro 3449
* 179 5
= 3230 3451
imp 65 3452
all 3453
= 3236 48
ind 65
= 3242 1
= 1 607
spec 49 1 413
refl 48
law 3460
subst 3458 48 0 3459 3461
subst 3457 0 48 3462 3247
mp 3455 3456 3463
= 3278 1
= 3275 1
+ 64 5
* 6 17
= 1 3468
spec 62 1 413
spec 61 5 3470
refl 3451
law 3472
subst 3469 3451 3467 3471 3473
= 3275 42
refl 3273
law 3476
subst 3475 59 64 413 3477
subst 3466 3467 3451 3474 3478
subst 3465 3273 3451 3479 3281
intro 3480
gen 3481
mp 3454 3464 3482
gen 3483
mp 67 3450 3484
intro 3485
* 6 179
+ 3230 179
= 3487 3488
imp 61 3489
all 3490
+ 3236 0
= 1863 3492
ind 61
= 1867 1
+ 3242 0
= 1 3496
add0 3236
law 3498
refl 3492
law 3500
subst 3497 3492 3236 3499 3501
subst 570 3236 3492 3502 3250
subst 3495 0 3492 3503 1871
mp 3493 3494 3504
* 154 6
= 3506 1
+ 981 154
= 3508 1
+ 60 6
+ 69 5
+ 3511 154
= 3512 1
+ 60 5
s 3514
+ 3511 17
s 3516
= 3517 1
+ 3273 1
s 3519
+ 3275 5
s 3521
= 3522 1
+ 3273 179
+ 3275 6
= 3525 2383
refl 3524
law 3527
subst 3526 3273 3230 3284 3528
= 1 3525
addS 3273 1
law 3531
subst 3530 3524 3520 3532 3528
subst 3523 3524 3488 3529 3533
= 3517 179
+ 3511 1
+ 237 5
= 3536 3537
+ 595 1
+ 370 5
= 3539 3540
all 3541
spec 29 59 413
spec 3542 1 3543
spec 3538 5 3544
refl 3515
law 3546
subst 3535 3514 3519 3545 3547
subst 3518 3520 3488 3534 3548
addS 60 5
law 3550
subst 3513 3515 3488 3549 3551
= 3508 2387
subst 3553 58 60 413 2002
subst 3509 3510 3488 3552 3554
mulS 6 1
law 3556
subst 3507 2000 3488 3555 3557
intro 3558
gen 3559
mp 3491 3505 3560
gen 3561
mp 63 3486 3562
intro 3563
* 51 179
= 3565 179
imp 56 3566
all 3567
* 51 0
= 3569 0
ind 56
mul0 51
law 3572
mp 3570 3571 3573
* 51 6
= 3575 1
+ 55 51
* 51 5
+ 3578 51
= 3579 1
+ 55 0
s 3581
+ 3578 0
s 3583
= 3584 1
s 55
s 3578
= 3587 179
refl 3586
law 3589
subst 3588 55 1 413 3590
= 3584 179
add0 55
law 3593
refl 3582
law 3595
subst 3592 3581 55 3594 3596
subst 3585 3586 179 3591 3597
addS 55 0
law 3599
subst 3580 3582 179 3598 3600
mulS 51 1
law 3602
subst 3576 3577 179 3601 3603
intro 3604
gen 3605
mp 3568 3574 3606
mp 57 3564 3607
intro 3608
* 5 51
= 3610 1
+ 3236 1
+ 3242 5
= 3613 1
= 3613 13
refl 3612
law 3616
subst 3615 3236 0 3247 3617
subst 3614 2 1 604 3618
mulS 1 0
law 3620
subst 3611 3612 1 3619 3621
gen 3622
mp 54 3609 3623
intro 3624
* 0 179
= 3626 0
imp 49 3627
all 3628
* 0 0
= 3630 0
ind 49
mul0 0
law 3633
mp 3631 3632 3634
* 0 6
= 3636 1
+ 48 0
+ 607 0
= 3639 1
add0 48
law 3641
subst 3640 48 0 413 3642
mulS 0 1
law 3644
subst 3637 3638 0 3643 3645
intro 3646
gen 3647
mp 3629 3635 3648
mp 50 3625 3649
intro 3650
= 108 25
= 107 17
imp 3652 3653
= 123 8
imp 3655 692
all 3656
spec 40 17 413
spec 3657 5 3658
spec 3654 1 3659
= 130 1
= 2494 1
spec 14 5 2143
subst 3662 13 8 3663 413
subst 3661 42 8 3664 2537
mp 36 3660 3665
intro 3666
gen 3667
gen 3668
gen 3669
mp 47 3651 3670
intro 3671
+ 17 179
= 3673 2381
imp 3674 37
imp 38 3675
all 3676
= 2150 2148
imp 3678 99
ind 38
subst 3207 2148 1 2154 413
subst 352 2150 1 3681 2404
intro 3682
mp 3679 3680 3683
= 2489 9
inj 25 8
law 3686
+ 107 6
= 3688 1
subst 3689 2381 9 3439 413
= 1 3688
addS 17 1
law 3692
refl 3673
law 3694
subst 3691 3673 2489 3693 3695
subst 2492 3673 9 3690 3696
mp 3685 3687 3697
mp 36 413 3698
intro 3699
intro 3700
gen 3701
mp 3677 3684 3702
gen 3703
gen 3704
mp 41 3672 3705
intro 3706
+ 107 18
= 3708 1
+ 3317 5
= 3710 1
+ 3020 1
+ 17 107
+ 3713 1
+ 17 108
= 3714 3715
spec 2998 17 2999
spec 3716 1 3717
= 3710 13
spec 2505 5 2506
refl 19
law 3721
subst 3719 18 3020 3720 3722
subst 3711 3712 31 3718 3723
= 1 3710
+ 3317 1
+ 107 25
= 3726 3727
= 3131 3041
all 3729
spec 23 17 413
spec 3730 5 3731
spec 3728 1 3732
subst 3725 19 20 3733 3722
subst 3709 19 31 3724 3734
gen 3735
gen 3736
gen 3737
mp 35 3707 3738
intro 3739
+ 17 13
+ 130 17
= 1 3742
spec 3730 1 3731
spec 2997 5 3744
refl 26
law 3746
subst 3743 26 3741 3745 3747
= 3708 108
refl 20
law 3750
subst 3749 8 13 2415 3751
subst 3709 3741 26 3748 3752
subst 3711 20 26 3753 3733
gen 3754
gen 3755
gen 3756
mp 30 3740 3757
intro 3758
+ 18 179
+ 17 2381
= 3760 3761
imp 21 3762
all 3763
+ 8 0
+ 5 2148
= 3765 3766
ind 21
+ 18 0
= 3769 1
= 18 25
= 1 2150
refl 2148
law 3773
subst 3772 2148 1 2154 3774
refl 8
law 3776
subst 3771 1 2148 3775 3777
add0 8
law 3779
subst 3770 8 3766 3778 3780
mp 3767 3768 3781
+ 3317 6
= 3783 1
s 19
s 3710
= 3786 1
s 20
s 3708
= 3789 1
+ 17 9
+ 107 3392
= 3792 108
= 1 2395
subst 3794 2381 9 3439 2462
refl 3791
law 3796
subst 3793 9 2381 3795 3797
= 1 3792
addS 17 8
law 3800
subst 3799 3791 3788 3801 3797
subst 3790 3791 3761 3798 3802
= 3786 179
refl 3785
law 3805
subst 3804 19 20 413 3806
subst 3787 3788 3761 3803 3807
addS 18 1
law 3809
subst 3784 3785 3761 3808 3810
intro 3811
gen 3812
mp 3764 3782 3813
gen 3814
gen 3815
mp 24 3759 3816
intro 3817
+ 179 5
= 2381 3819
imp 14 3820
all 3821
= 2148 2
ind 14
+ 0 5
= 1 3825
refl 2
law 3827
subst 3826 2 1 604 3828
subst 3205 1 2 3829 2154
mp 3823 3824 3830
= 3392 1
s 13
+ 6 17
= 1 3834
spec 11 1 413
spec 10 5 3836
refl 3819
law 3838
subst 3835 3819 3833 3837 3839
= 3392 179
refl 9
law 3842
subst 3841 8 13 413 3843
subst 3832 3833 3819 3840 3844
subst 2396 9 3819 3845 3439
intro 3846
gen 3847
mp 3822 3831 3848
gen 3849
mp 16 3818 3850
intro 3851
+ 6 179
s 2381
= 3853 3854
imp 10 3855
all 3856
+ 179 0
= 3858 2149
ind 10
+ 6 0
= 3861 1
subst 2334 1 2148 3775 2357
add0 179
law 3864
subst 3862 179 2149 3863 3865
mp 3859 3860 3866
+ 154 6
= 3868 1
s 7
s 2397
= 3871 1
s 9
s 3392
= 3874 179
refl 3873
law 3876
subst 3875 9 2381 3795 3877
= 3871 179
refl 3870
law 3880
subst 3879 7 9 413 3881
subst 3872 3873 3854 3878 3882
addS 6 1
law 3884
subst 3869 3870 3854 3883 3885
intro 3886
gen 3887
mp 3857 3867 3888
gen 3889
mp 12 3852 3890
intro 3891
+ 0 179
= 3893 179
imp 3 3894
all 3895
+ 0 0
= 3897 0
ind 3
add0 0
law 3900
mp 3898 3899 3901
+ 0 6
= 3903 1
s 2
s 3825
= 3906 179
refl 3905
law 3908
subst 3907 2 1 413 3909
addS 0 1
law 3911
subst 3904 3905 179 3910 3912
intro 3913
gen 3914
mp 3896 3902 3915
mp 4 3892 3916"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((n1 * n2) + n3) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((n1 * n2) + n3) = n0)))))) :=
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
