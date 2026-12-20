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
imp 33 10
all 34
imp 35 10
all 36
all 37"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 136 135
imp 98 149
all 150
all 151
+ 51 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 157 146
all 158
= 153 6
imp 160 89
all 161
imp 162 89
all 163
s 102
= 7 165
imp 166 89
all 167
imp 168 89
* 165 1
+ 170 5
= 171 17
imp 172 89
all 173
imp 174 89
imp 175 89
imp 169 176
imp 177 89
imp 178 89
all 179
imp 180 89
all 181
all 182
= 7 102
imp 184 89
all 185
imp 186 89
+ 69 1
= 188 102
imp 189 89
imp 187 190
imp 191 89
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
imp 197 89
imp 157 198
all 199
all 200
= 17 0
= 5 0
imp 202 203
= 153 102
imp 205 89
all 206
imp 207 89
v n4
= 7 209
imp 210 89
all 211
imp 212 89
* 102 17
+ 214 1
= 215 209
imp 216 89
imp 213 217
imp 218 89
imp 219 89
all 220
imp 221 89
imp 208 222
imp 223 89
imp 204 224
imp 225 89
imp 192 226
all 227
all 228
all 229
all 230
imp 203 140
= 153 17
imp 233 89
all 234
imp 235 89
imp 236 195
imp 237 89
imp 232 238
imp 239 89
imp 240 89
all 241
imp 242 89
hyp
= 188 209
imp 245 89
imp 187 246
imp 247 89
imp 248 89
all 249
imp 250 89
imp 251 89
all 252
imp 253 89
imp 157 254
spec 200 5 244
spec 255 1 256
= 0 1
imp 258 89
imp 259 157
imp 92 260
spec 151 0 244
spec 261 1 262
spec 92 1 244
mp 92 263 264
refl 0
law 266
subst 140 0 1 244 267
mp 140 244 268
intro 269
mp 259 265 270
mp 157 257 271
imp 202 140
* 102 5
+ 274 1
= 275 209
imp 276 89
imp 213 277
imp 278 89
imp 279 89
all 280
imp 281 89
imp 208 282
imp 283 89
imp 273 284
imp 285 89
imp 286 89
all 287
imp 288 89
= 102 0
imp 290 140
= 153 209
imp 292 89
all 293
imp 294 89
v n5
= 7 296
imp 297 89
all 298
imp 299 89
* 209 5
+ 301 1
= 302 296
imp 303 89
imp 300 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 295 309
imp 310 89
imp 291 311
imp 312 89
imp 313 89
all 314
imp 315 89
spec 314 5 244
imp 290 202
* 209 102
+ 319 1
= 320 296
imp 321 89
imp 300 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 295 327
imp 328 89
imp 318 329
imp 330 89
imp 219 331
= 209 0
imp 333 203
= 153 296
imp 335 89
all 336
imp 337 89
v n6
= 7 339
imp 340 89
all 341
imp 342 89
* 296 17
+ 344 1
= 345 339
imp 346 89
imp 343 347
imp 348 89
imp 349 89
all 350
imp 351 89
imp 338 352
imp 353 89
imp 334 354
imp 355 89
imp 306 356
all 357
= 188 339
imp 359 89
imp 187 360
imp 361 89
v n7
= 215 363
imp 364 89
imp 213 365
imp 366 89
imp 367 89
all 368
imp 369 89
imp 208 370
imp 371 89
imp 204 372
imp 373 89
imp 362 374
all 375
all 376
spec 230 102 244
spec 377 17 378
spec 358 5 379
spec 332 1 380
mp 192 381 244
mp 226 317 382
intro 383
mp 316 244 384
intro 385
gen 386
mp 194 244 387
intro 388
dne 389
mp 289 244 390
intro 391
gen 392
mp 197 272 393
intro 394
dne 395
mp 243 244 396
intro 397
= 0 0
imp 140 399
= 7 17
imp 401 89
all 402
imp 403 89
* 5 0
+ 405 1
= 406 17
imp 407 89
imp 404 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 157 413
imp 414 89
imp 400 415
imp 416 89
spec 241 0 244
intro 267
mp 400 244 419
imp 157 259
spec 138 0 244
spec 421 1 422
mp 157 423 244
= 1 5
refl 1
law 426
subst 425 1 0 244 427
mp 258 424 428
intro 429
dne 430
intro 431
mp 414 420 432
intro 433
mp 417 418 434
intro 435
mp 243 244 436
intro 437
mp 141 398 438
intro 439
dne 440
gen 441
gen 442
intro 443
= 0 17
spec 421 17 422
= 153 117
imp 447 89
all 448
imp 449 89
imp 135 157
imp 450 451
imp 98 157
imp 236 453
all 454
spec 115 51 244
spec 455 142 456
spec 452 17 457
imp 92 163
spec 124 0 244
spec 459 1 460
mp 92 461 264
mp 163 458 462
mp 187 244 244
intro 464
intro 465
mp 191 244 466
intro 467
dne 468
mp 187 463 469
mp 208 446 470
= 1 102
refl 17
law 473
subst 472 17 0 244 474
mp 445 471 475
intro 476
dne 477
intro 478
mp 204 244 479
spec 220 1 244
mp 192 481 244
intro 482
intro 483
mp 223 480 484
intro 485
intro 486
gen 487
gen 488
gen 489
gen 490
mp 231 444 491
intro 492
spec 158 1 244
mp 157 494 244
imp 282 89
all 496
imp 497 89
= 188 296
imp 499 89
imp 187 500
imp 501 89
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
= 1 17
refl 5
law 510
subst 509 5 142 244 511
= 7 117
imp 513 89
all 514
imp 515 89
* 117 1
+ 517 5
= 518 209
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
imp 525 89
all 526
spec 182 1 244
spec 181 17 528
s 209
= 7 530
imp 531 89
all 532
imp 533 89
* 165 5
+ 535 1
= 536 296
imp 537 89
imp 534 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 543 89
all 544
imp 545 89
s 296
= 7 547
imp 548 89
all 549
imp 550 89
* 530 5
+ 552 1
= 553 339
imp 554 89
imp 551 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
spec 561 1 244
= 118 165
imp 565 89
all 566
imp 567 89
imp 568 520
imp 569 89
spec 541 5 244
mp 568 244 244
mp 519 572 244
intro 573
mp 570 571 574
intro 575
mp 543 564 576
intro 577
mp 563 244 578
intro 579
gen 580
mp 521 244 581
intro 582
dne 583
intro 584
mp 522 244 244
intro 586
intro 587
mp 524 244 588
intro 589
dne 590
mp 522 585 591
intro 592
mp 516 244 244
intro 594
intro 595
mp 524 244 596
intro 597
dne 598
mp 516 593 599
intro 600
mp 525 601 244
mp 546 244 602
intro 603
gen 604
mp 527 529 605
intro 606
dne 607
subst 508 142 5 512 608
mp 498 244 609
intro 610
gen 611
mp 145 495 612
intro 613
dne 614
intro 615
gen 616
gen 617
mp 201 493 618
intro 619
= 171 117
imp 621 89
all 622
imp 623 89
imp 624 89
imp 169 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 181 630
all 631
= 518 0
imp 633 89
all 634
imp 635 89
imp 636 89
imp 516 637
imp 638 89
imp 639 89
all 640
imp 641 89
ind 181
+ 58 0
= 644 0
imp 645 89
all 646
imp 647 89
imp 648 89
imp 163 649
imp 650 89
spec 640 0 244
spec 163 1 244
mp 163 244 653
* 142 0
+ 655 0
= 656 0
spec 646 0 244
* 6 0
+ 659 0
= 660 1
mul0 142
law 662
add0 655
law 664
subst 661 655 0 663 665
mp 657 658 666
intro 667
mp 648 654 668
intro 669
mp 651 652 670
intro 671
mp 642 643 672
* 530 1
+ 674 5
= 675 165
imp 676 89
all 677
imp 678 89
imp 679 89
imp 534 680
imp 681 89
imp 682 89
all 683
imp 684 89
mp 175 244 244
intro 686
intro 687
mp 177 244 688
intro 689
dne 690
* 547 1
+ 692 5
= 693 530
imp 694 89
all 695
imp 696 89
imp 697 89
imp 551 698
imp 699 89
imp 700 89
all 701
imp 702 89
= 6 165
imp 704 89
s 117
+ 706 1
= 707 530
imp 708 89
all 709
imp 710 89
+ 674 117
= 712 165
imp 713 89
all 714
imp 715 89
imp 716 89
imp 711 717
imp 718 89
spec 701 6 244
= 118 530
imp 721 89
all 722
imp 723 89
+ 165 1
= 725 5
imp 726 89
all 727
imp 728 89
= 117 1
imp 730 89
s 165
+ 732 1
= 733 5
imp 734 89
all 735
imp 736 89
imp 731 737
imp 729 738
spec 151 6 244
spec 739 165 740
mp 724 741 244
mp 705 742 244
mp 711 244 743
+ 170 6
= 745 117
spec 714 1 244
+ 552 117
= 748 1
s 171
+ 552 17
s 751
= 752 142
refl 750
law 754
subst 753 171 17 244 755
addS 170 5
law 757
subst 749 750 117 756 758
mp 746 747 759
intro 760
mp 716 744 761
intro 762
mp 719 720 763
intro 764
mp 703 244 765
intro 766
= 153 530
imp 768 89
all 769
imp 770 89
+ 674 0
= 772 165
imp 773 89
all 774
imp 775 89
imp 776 89
imp 771 777
imp 778 89
spec 701 0 244
spec 163 102 244
mp 771 244 781
* 165 142
+ 783 0
= 784 117
spec 774 142 244
* 530 6
+ 787 0
= 788 1
+ 170 165
+ 552 530
= 791 1
+ 64 1
+ 64 117
= 793 794
= 1 530
= 1 117
refl 6
law 798
subst 797 6 165 244 799
refl 165
law 801
subst 796 165 6 800 802
+ 58 6
refl 804
law 805
subst 795 6 165 803 806
subst 792 745 117 759 807
mulS 165 1
law 809
add0 783
law 811
subst 789 783 790 810 812
subst 789 790 117 808 813
mp 785 786 814
intro 815
mp 776 782 816
intro 817
mp 779 780 818
intro 819
mp 703 244 820
intro 821
mp 705 767 822
intro 823
dne 824
mp 703 244 825
intro 826
gen 827
mp 174 691 828
intro 829
dne 830
intro 831
mp 169 244 244
intro 833
intro 834
mp 177 244 835
intro 836
dne 837
mp 169 832 838
mp 685 244 839
intro 840
gen 841
mp 180 244 842
intro 843
dne 844
intro 845
gen 846
mp 632 673 847
gen 848
mp 183 620 849
intro 850
gen 462
mp 164 851 852
intro 853
spec 147 1 244
mp 141 855 430
intro 856
gen 857
mp 159 854 858
intro 859
= 725 17
imp 861 89
all 862
imp 863 89
mp 141 855 244
+ 530 1
= 866 102
imp 867 89
all 868
imp 869 89
spec 868 1 244
+ 530 5
= 872 1
+ 102 5
+ 209 17
= 1 875
refl 874
law 877
subst 876 874 17 244 878
subst 472 17 874 879 474
+ 209 1
= 872 881
+ 1 102
+ 51 883
+ 102 142
+ 209 6
= 1 886
= 886 1
+ 102 153
+ 51 5
+ 209 890
= 891 1
+ 51 103
+ 209 5
+ 51 894
= 895 153
+ 1 209
= 881 897
spec 15 102 244
spec 898 1 899
refl 893
law 901
subst 896 103 883 900 902
+ 209 153
+ 51 881
= 904 905
+ 296 8
+ 296 1
+ 5 908
= 907 909
all 910
spec 34 102 244
spec 911 51 912
spec 906 1 913
subst 892 893 884 903 914
= 886 881
= 6 1
+ 1 51
spec 15 1 244
spec 14 51 919
+ 5 51
= 1 921
= 921 1
+ 1 0
s 924
+ 5 0
s 926
= 927 142
add0 1
law 929
refl 925
law 931
subst 928 924 1 930 932
addS 1 0
law 934
subst 923 925 142 933 935
refl 918
law 937
subst 922 918 142 936 938
subst 917 918 153 920 939
refl 885
law 941
subst 916 142 153 940 942
subst 888 889 884 915 943
subst 887 885 884 944 942
+ 51 102
+ 946 1
+ 51 209
+ 948 5
= 949 1
+ 948 1
= 951 905
+ 890 1
+ 51 8
= 953 954
all 955
spec 23 51 244
spec 956 102 957
spec 952 1 958
subst 950 893 884 903 959
= 872 13
= 530 1
+ 102 51
spec 898 51 899
+ 209 51
= 1 965
= 965 1
+ 102 0
s 968
+ 209 0
s 970
= 971 142
add0 102
law 973
refl 969
law 975
subst 972 968 102 974 976
addS 102 0
law 978
subst 967 969 165 977 979
refl 963
law 981
subst 966 963 165 980 982
subst 962 963 946 964 983
refl 725
law 985
subst 961 165 946 984 986
subst 873 947 884 960 987
subst 873 884 885 945 988
subst 882 142 5 512 989
subst 873 874 17 880 990
mp 861 871 991
intro 992
mp 870 244 993
intro 994
gen 995
mp 145 865 996
intro 997
dne 998
mp 864 244 999
intro 1000
= 102 1
= 102 103
= 1 968
+ 17 0
add0 17
law 1006
refl 1005
law 1008
subst 1004 1005 17 1007 1009
subst 1003 0 1 428 1010
subst 1002 25 5 244 1011
mp 37 244 1012
intro 1013
dne 1014
mp 864 244 1015
intro 1016
mp 141 1001 1017
intro 1018
dne 1019
mp 864 244 1020
intro 1021
gen 1022
mp 97 244 1023
intro 1024
dne 1025
intro 1026
intro 1027
gen 1028
gen 1029
mp 152 860 1030
intro 1031
= 142 0
imp 1033 89
= 6 142
imp 1035 89
all 1036
imp 1037 89
imp 1034 1038
imp 147 1039
all 1040
imp 399 89
= 0 142
imp 1043 89
all 1044
imp 1045 89
imp 1042 1046
ind 147
mp 399 244 267
intro 1049
dne 1050
intro 1051
mp 1047 1048 1052
= 142 142
spec 1036 1 244
refl 142
law 1056
mp 1054 1055 1057
intro 1058
intro 1059
intro 1060
gen 1061
mp 1041 1053 1062
mp 148 1032 1063
intro 1064
= 118 17
imp 1066 89
all 1067
imp 1068 89
spec 130 5 244
= 8 17
imp 1071 89
all 1072
imp 1073 89
imp 98 729
imp 864 1075
= 866 17
imp 1077 89
all 1078
imp 1079 89
= 866 5
imp 1081 89
all 1082
imp 1083 89
imp 98 1084
imp 1080 1085
all 1086
spec 115 6 244
spec 1087 1 1088
spec 1076 5 1089
mp 135 1090 244
spec 100 1 244
spec 99 5 1092
subst 509 5 1 244 511
mp 425 1093 1094
mp 1074 1091 1095
mp 1069 1070 1096
intro 1097
intro 1098
gen 1099
gen 1100
mp 139 1065 1101
intro 1102
nz 1
law 1104
+ 5 142
= 1106 926
+ 1 6
= 1108 924
= 6 0
imp 1109 1110
+ 1 117
= 1112 13
= 117 5
imp 1113 1114
all 1115
spec 46 142 244
spec 1116 0 1117
spec 1111 5 1118
+ 17 6
= 1120 1
+ 117 5
= 1122 1
= 1 1005
add0 5
law 1125
refl 926
law 1127
subst 1124 926 5 1126 1128
subst 1123 5 926 1129 244
+ 51 13
= 1 1122
+ 51 17
+ 1133 5
= 1134 1
+ 51 18
= 1136 153
= 25 42
spec 15 5 244
spec 1138 1 1139
refl 954
law 1141
subst 1137 8 13 1140 1142
+ 1133 1
+ 51 25
= 1144 1145
spec 956 5 957
spec 1146 1 1147
subst 1135 954 1131 1143 1148
= 1122 13
spec 1138 51 1139
+ 17 51
= 1 1152
= 1152 1
s 1005
= 1155 142
refl 927
law 1157
subst 1156 926 5 1126 1158
addS 5 0
law 1160
subst 1154 927 6 1159 1161
refl 921
law 1163
subst 1153 921 6 1162 1164
subst 730 921 890 1151 1165
refl 7
law 1167
subst 1150 6 890 1166 1168
subst 1123 953 1131 1149 1169
subst 1132 7 1131 1170 1168
+ 5 153
+ 17 890
= 1173 1
+ 17 153
= 1175 1145
+ 102 8
+ 5 103
= 1177 1178
all 1179
spec 34 5 244
spec 1180 51 1181
spec 1176 1 1182
subst 1174 954 1131 1143 1183
= 1120 25
refl 1106
law 1186
subst 1185 142 153 940 1187
subst 1121 1172 1131 1184 1188
subst 1121 1131 7 1171 1189
subst 1121 7 926 1130 1190
mp 1107 1119 1191
mp 1033 1105 1192
mp 89 244 1193
intro 1194
gen 1195
mp 128 244 1196
intro 1197
dne 1198
intro 1199
gen 1200
mp 131 1103 1201
intro 1202
= 725 117
imp 1204 89
all 1205
imp 1206 89
spec 1205 1 244
+ 165 5
= 1209 142
= 1 874
refl 25
law 1212
subst 1211 25 5 244 1213
subst 509 5 25 1214 511
= 1209 1
+ 51 42
s 25
s 874
= 1 1219
= 1219 1
+ 42 51
+ 5 102
+ 1223 51
= 1224 1
+ 1 1133
= 1172 954
spec 34 1 244
spec 33 51 1228
spec 1227 17 1229
+ 1 1152
+ 5 963
= 1232 8
= 103 883
spec 15 17 244
spec 1234 51 1235
refl 1231
law 1237
subst 1233 1152 1133 1236 1238
+ 1223 1
= 1240 1178
spec 23 1 244
spec 22 17 1242
spec 1241 51 1243
subst 1225 1231 1226 1239 1244
subst 1225 1226 1217 1230 1245
s 42
= 1 1224
+ 42 0
s 1249
+ 1223 0
s 1251
= 1252 142
add0 42
law 1254
refl 1250
law 1256
subst 1253 1249 42 1255 1257
addS 42 0
law 1259
subst 1225 1250 1247 1258 1260
refl 1222
law 1262
subst 1248 1222 1247 1261 1263
= 1219 142
spec 1234 1 1235
refl 1218
law 1267
subst 1265 25 42 1266 1268
subst 1221 1247 1222 1264 1269
subst 1221 1222 1217 1246 1270
subst 1220 1218 1217 1271 1268
+ 946 5
= 1273 1
+ 51 874
= 1275 153
refl 1145
law 1277
subst 1276 25 42 1266 1278
= 947 893
spec 956 17 957
spec 1280 1 1281
subst 1274 1145 1217 1279 1282
= 1209 13
= 165 1
= 1 963
= 963 1
= 969 142
refl 1155
law 1289
subst 1288 1005 17 1007 1290
addS 17 0
law 1292
subst 1287 1155 117 1291 1293
refl 1152
law 1295
subst 1286 1152 117 1294 1296
subst 1285 1152 1133 1236 1297
refl 118
law 1299
subst 1284 117 1133 1298 1300
subst 1216 1144 1217 1283 1301
subst 1216 1217 1218 1272 1302
subst 1210 25 5 1215 1303
mp 119 1208 1304
intro 1305
mp 1207 244 1306
intro 1307
gen 1308
mp 97 244 1309
intro 1310
dne 1311
intro 1312
gen 1313
gen 1314
mp 125 1203 1315
intro 1316
= 881 17
imp 1318 89
all 1319
imp 1320 89
= 908 102
imp 1322 89
all 1323
imp 1324 89
+ 209 8
= 1326 17
spec 1323 8 244
+ 296 18
= 1329 1
= 1 894
refl 103
law 1332
subst 1331 103 17 244 1333
subst 472 17 103 1334 474
= 1329 13
= 1 209
+ 296 17
= 1 1338
refl 894
law 1340
subst 1339 894 102 244 1341
refl 102
law 1343
subst 1337 102 894 1342 1344
+ 5 209
+ 1 1346
+ 894 1
+ 1338 5
= 1 1349
= 1349 1
+ 1346 1
+ 17 296
+ 1353 5
= 1354 1
+ 5 897
spec 1180 1 1181
spec 32 209 1357
+ 5 881
+ 296 5
+ 17 1360
= 1361 25
+ 1 296
= 908 1363
spec 15 209 244
spec 1364 1 1365
refl 1359
law 1367
subst 1362 881 897 1366 1368
+ 1353 1
+ 17 908
= 1370 1371
+ 874 1
= 1373 1177
all 1374
spec 23 5 244
spec 1375 209 1376
spec 1372 1 1377
subst 1355 1359 1356 1369 1378
subst 1355 1356 1347 1358 1379
= 1349 13
spec 1364 5 1365
refl 1348
law 1383
subst 1381 894 1346 1382 1384
subst 1351 1352 1347 1380 1385
subst 1350 1348 1347 1386 1384
+ 209 13
+ 5 17
+ 296 1389
= 1390 1
+ 1 894
+ 5 1338
= 1393 8
refl 1392
law 1395
subst 1394 894 1346 1382 1396
+ 339 8
+ 339 1
+ 5 1399
= 1398 1400
all 1401
spec 34 209 244
spec 1402 1 1403
spec 910 5 1404
subst 1391 1392 1347 1397 1405
= 1329 908
refl 1326
law 1408
subst 1407 8 13 1140 1409
subst 1330 1388 1347 1406 1410
subst 1330 1347 1348 1387 1411
subst 1336 894 102 1345 1412
subst 1330 103 17 1335 1413
mp 1327 1328 1414
intro 1415
mp 1325 244 1416
intro 1417
gen 1418
mp 106 244 1419
intro 1420
dne 1421
mp 1321 244 1422
intro 1423
gen 1424
mp 106 244 1425
intro 1426
dne 1427
intro 1428
intro 1429
gen 1430
gen 1431
gen 1432
mp 116 1317 1433
intro 1434
= 926 1
spec 96 0 244
= 1005 1
subst 1438 5 1 244 1126
mp 1436 1437 1439
intro 1440
intro 1441
gen 1442
gen 1443
mp 101 1435 1444
intro 1445
spec 90 1 244
spec 3 1 244
mp 3 1447 1448
intro 1449
gen 1450
mp 93 1446 1451
intro 1452
* 69 142
* 5 142
* 17 1455
= 1454 1456
imp 84 1457
all 1458
* 59 0
* 1 0
* 5 1461
= 1460 1462
ind 84
* 69 0
= 1465 1
* 17 0
= 1467 70
= 1 405
mul0 1
law 1470
refl 1461
law 1472
subst 1469 1461 0 1471 1473
refl 405
law 1475
subst 1468 0 1461 1474 1476
= 1 1467
mul0 5
law 1479
subst 1478 405 0 1480 1476
subst 258 405 1462 1477 1481
mul0 59
law 1483
subst 1466 0 1462 1482 1484
mp 1463 1464 1485
* 214 6
= 1487 1
+ 82 69
* 214 5
+ 1490 214
= 1491 1
+ 83 69
* 102 69
+ 1494 214
= 1495 1
+ 59 5
* 17 1497
+ 69 17
* 102 1499
* 102 1
= 1500 1501
* 17 6
= 1 1503
mulS 5 1
law 1505
refl 1455
law 1507
subst 1504 1455 1497 1506 1508
refl 1498
law 1510
subst 1502 1497 1455 1509 1511
= 1 1500
* 102 188
+ 1494 1501
= 1514 1515
* 209 8
* 209 1
+ 301 1518
= 1517 1519
all 1520
spec 74 17 244
spec 1521 59 1522
spec 1516 5 1523
subst 1513 1498 1493 1524 1511
subst 1496 1498 1456 1512 1525
+ 1 214
= 1491 1527
refl 1489
law 1529
subst 1528 82 83 244 1530
subst 1492 1493 1456 1526 1531
mulS 69 1
law 1533
subst 1488 1489 1456 1532 1534
intro 1535
gen 1536
mp 1459 1486 1537
gen 1538
gen 1539
mp 87 1453 1540
intro 1541
+ 102 17
* 1543 5
= 1544 1
* 1 18
* 5 1543
= 1547 1
* 1 17
+ 1549 64
* 5 102
* 5 17
+ 1551 1552
= 1553 1
+ 70 64
+ 274 1552
= 1556 275
spec 66 1 244
spec 65 5 1558
refl 1555
law 1560
subst 1557 64 59 1559 1561
+ 1 1552
= 1553 1563
spec 65 17 1558
refl 1550
law 1566
subst 1564 1549 70 1565 1567
subst 1554 1555 77 1562 1568
* 5 103
+ 1551 59
= 1570 1571
spec 74 1 244
spec 73 17 1573
spec 1572 5 1574
subst 1548 1550 77 1569 1575
* 1543 1
* 1 1543
= 1577 1578
spec 66 18 244
spec 1579 1 1580
subst 1545 1546 77 1576 1581
gen 1582
gen 1583
gen 1584
mp 81 1542 1585
intro 1586
* 17 1106
* 17 142
+ 69 1589
= 1588 1590
imp 72 1591
all 1592
* 5 924
+ 59 405
= 1594 1595
ind 72
* 17 926
= 1598 1
= 69 1
+ 59 0
+ 69 0
= 1602 188
refl 1601
law 1604
subst 1603 0 405 1481 1605
= 1 1602
add0 59
law 1608
subst 1607 1601 59 1609 1605
subst 1600 1601 1595 1606 1610
= 1598 70
refl 1594
law 1613
subst 1612 924 1 930 1614
subst 1599 59 1595 1611 1615
mp 1596 1597 1616
* 102 1120
= 1618 1
* 17 9
s 18
* 102 1621
= 1622 1
+ 68 17
* 102 18
+ 1625 102
= 1626 1
+ 71 17
+ 214 274
+ 1629 102
= 1630 1
+ 70 17
+ 69 1632
+ 274 102
+ 214 1634
= 1635 215
* 102 6
= 1 1637
mulS 17 1
law 1639
refl 1589
law 1641
subst 1638 1589 1632 1640 1642
refl 1633
law 1644
subst 1636 1632 1589 1643 1645
+ 1629 1
+ 214 275
= 1647 1648
+ 319 5
+ 1650 1
+ 319 8
= 1651 1652
all 1653
spec 23 69 244
spec 1654 70 1655
spec 1649 17 1656
subst 1631 1633 1590 1646 1657
= 1626 883
refl 1624
law 1660
subst 1659 68 71 244 1661
subst 1627 1628 1590 1658 1662
mulS 17 8
law 1664
subst 1623 1624 1590 1663 1665
= 1618 1501
addS 5 1
law 1668
refl 1588
law 1670
subst 1667 1106 9 1669 1671
subst 1619 1620 1590 1666 1672
intro 1673
gen 1674
mp 1593 1617 1675
gen 1676
gen 1677
mp 75 1587 1678
intro 1679
* 142 5
= 1455 1681
imp 65 1682
all 1683
= 1461 48
ind 65
= 405 1
* 0 5
= 1 1688
spec 49 1 244
refl 48
law 1691
subst 1689 48 0 1690 1692
subst 1687 0 48 1693 1471
mp 1685 1686 1694
= 1503 1
= 1499 1
+ 64 5
* 6 17
= 1 1699
spec 62 1 244
spec 61 5 1701
refl 1681
law 1703
subst 1700 1681 1698 1702 1704
= 1499 42
refl 1497
law 1707
subst 1706 59 64 244 1708
subst 1697 1698 1681 1705 1709
subst 1696 1497 1681 1710 1506
intro 1711
gen 1712
mp 1684 1695 1713
gen 1714
mp 67 1680 1715
intro 1716
* 6 142
+ 1455 142
= 1718 1719
imp 61 1720
all 1721
+ 1461 0
= 655 1723
ind 61
= 659 1
+ 405 0
= 1 1727
add0 1461
law 1729
refl 1723
law 1731
subst 1728 1723 1461 1730 1732
subst 258 1461 1723 1733 1474
subst 1726 0 1723 1734 663
mp 1724 1725 1735
* 117 6
= 1737 1
* 117 5
+ 1739 117
= 1740 1
+ 60 6
+ 69 5
+ 1743 117
= 1744 1
+ 60 5
s 1746
+ 1743 17
s 1748
= 1749 1
+ 1497 1
s 1751
+ 1499 5
s 1753
= 1754 1
+ 1497 142
+ 1499 6
= 1757 1108
refl 1756
law 1759
subst 1758 1497 1455 1509 1760
= 1 1757
addS 1497 1
law 1763
subst 1762 1756 1752 1764 1760
subst 1755 1756 1719 1761 1765
= 1749 142
+ 1743 1
+ 188 5
= 1768 1769
+ 214 5
+ 1771 1
+ 215 5
= 1772 1773
all 1774
spec 29 59 244
spec 1775 1 1776
spec 1770 5 1777
refl 1747
law 1779
subst 1767 1746 1751 1778 1780
subst 1750 1752 1719 1766 1781
addS 60 5
law 1783
subst 1745 1747 1719 1782 1784
= 1740 1112
subst 1786 58 60 244 806
subst 1741 1742 1719 1785 1787
mulS 6 1
law 1789
subst 1738 804 1719 1788 1790
intro 1791
gen 1792
mp 1722 1736 1793
gen 1794
mp 63 1717 1795
intro 1796
* 51 142
= 1798 142
imp 56 1799
all 1800
* 51 0
= 1802 0
ind 56
mul0 51
law 1805
mp 1803 1804 1806
* 51 6
= 1808 1
+ 55 51
* 51 5
+ 1811 51
= 1812 1
+ 55 0
s 1814
+ 1811 0
s 1816
= 1817 1
s 55
s 1811
= 1820 142
refl 1819
law 1822
subst 1821 55 1 244 1823
= 1817 142
add0 55
law 1826
refl 1815
law 1828
subst 1825 1814 55 1827 1829
subst 1818 1819 142 1824 1830
addS 55 0
law 1832
subst 1813 1815 142 1831 1833
mulS 51 1
law 1835
subst 1809 1810 142 1834 1836
intro 1837
gen 1838
mp 1801 1807 1839
mp 57 1797 1840
intro 1841
* 5 51
= 1843 1
+ 1461 1
+ 405 5
= 1846 1
= 1846 13
refl 1845
law 1849
subst 1848 1461 0 1471 1850
subst 1847 2 1 1448 1851
mulS 1 0
law 1853
subst 1844 1845 1 1852 1854
gen 1855
mp 54 1842 1856
intro 1857
* 0 142
= 1859 0
imp 49 1860
all 1861
* 0 0
= 1863 0
ind 49
mul0 0
law 1866
mp 1864 1865 1867
* 0 6
= 1869 1
+ 48 0
+ 1688 0
= 1872 1
add0 48
law 1874
subst 1873 48 0 244 1875
mulS 0 1
law 1877
subst 1870 1871 0 1876 1878
intro 1879
gen 1880
mp 1862 1868 1881
mp 50 1858 1882
intro 1883
= 103 25
= 102 17
imp 1885 1886
= 881 8
= 209 5
imp 1888 1889
all 1890
spec 40 17 244
spec 1891 5 1892
spec 1887 1 1893
= 874 1
= 1223 1
spec 14 5 919
subst 1896 13 8 1897 244
subst 1895 42 8 1898 1266
mp 36 1894 1899
intro 1900
gen 1901
gen 1902
gen 1903
mp 47 1884 1904
intro 1905
+ 17 142
= 1907 1106
imp 1908 37
imp 38 1909
all 1910
= 926 924
imp 1912 94
ind 38
= 17 1
subst 1438 924 1 930 244
subst 1915 926 1 1916 1129
intro 1917
mp 1913 1914 1918
= 1218 9
inj 25 8
law 1921
+ 102 6
= 1923 1
subst 1924 1106 9 1669 244
= 1 1923
addS 17 1
law 1927
refl 1907
law 1929
subst 1926 1907 1218 1928 1930
subst 1221 1907 9 1925 1931
mp 1920 1922 1932
mp 36 244 1933
intro 1934
intro 1935
gen 1936
mp 1911 1919 1937
gen 1938
gen 1939
mp 41 1906 1940
intro 1941
+ 102 18
= 1943 1
+ 1543 5
= 1945 1
+ 1389 1
+ 17 102
+ 1948 1
+ 17 103
= 1949 1950
spec 1375 17 1376
spec 1951 1 1952
= 1945 13
spec 1234 5 1235
refl 19
law 1956
subst 1954 18 1389 1955 1957
subst 1946 1947 31 1953 1958
= 1 1945
+ 1543 1
+ 102 25
= 1961 1962
= 1348 1326
all 1964
spec 23 17 244
spec 1965 5 1966
spec 1963 1 1967
subst 1960 19 20 1968 1957
subst 1944 19 31 1959 1969
gen 1970
gen 1971
gen 1972
mp 35 1942 1973
intro 1974
+ 17 13
+ 874 17
= 1 1977
spec 1965 1 1966
spec 1374 5 1979
refl 26
law 1981
subst 1978 26 1976 1980 1982
= 1943 103
refl 20
law 1985
subst 1984 8 13 1140 1986
subst 1944 1976 26 1983 1987
subst 1946 20 26 1988 1968
gen 1989
gen 1990
gen 1991
mp 30 1975 1992
intro 1993
+ 18 142
+ 17 1106
= 1995 1996
imp 21 1997
all 1998
+ 8 0
+ 5 924
= 2000 2001
ind 21
+ 18 0
= 2004 1
= 18 25
= 1 926
refl 924
law 2008
subst 2007 924 1 930 2009
refl 8
law 2011
subst 2006 1 924 2010 2012
add0 8
law 2014
subst 2005 8 2001 2013 2015
mp 2002 2003 2016
+ 1543 6
= 2018 1
s 19
s 1945
= 2021 1
s 20
s 1943
= 2024 1
+ 17 9
+ 102 1621
= 2027 103
= 1 1120
subst 2029 1106 9 1669 1187
refl 2026
law 2031
subst 2028 9 1106 2030 2032
= 1 2027
addS 17 8
law 2035
subst 2034 2026 2023 2036 2032
subst 2025 2026 1996 2033 2037
= 2021 142
refl 2020
law 2040
subst 2039 19 20 244 2041
subst 2022 2023 1996 2038 2042
addS 18 1
law 2044
subst 2019 2020 1996 2043 2045
intro 2046
gen 2047
mp 1999 2017 2048
gen 2049
gen 2050
mp 24 1994 2051
intro 2052
+ 142 5
= 1106 2054
imp 14 2055
all 2056
= 924 2
ind 14
+ 0 5
= 1 2060
refl 2
law 2062
subst 2061 2 1 1448 2063
subst 1436 1 2 2064 930
mp 2058 2059 2065
= 1621 1
s 13
+ 6 17
= 1 2069
spec 11 1 244
spec 10 5 2071
refl 2054
law 2073
subst 2070 2054 2068 2072 2074
= 1621 142
refl 9
law 2077
subst 2076 8 13 244 2078
subst 2067 2068 2054 2075 2079
subst 1121 9 2054 2080 1669
intro 2081
gen 2082
mp 2057 2066 2083
gen 2084
mp 16 2053 2085
intro 2086
+ 6 142
s 1106
= 2088 2089
imp 10 2090
all 2091
+ 142 0
= 2093 925
ind 10
+ 6 0
= 2096 1
subst 1035 1 924 2010 1057
add0 142
law 2099
subst 2097 142 925 2098 2100
mp 2094 2095 2101
+ 117 6
= 2103 1
s 7
s 1122
= 2106 1
s 9
s 1621
= 2109 142
refl 2108
law 2111
subst 2110 9 1106 2030 2112
= 2106 142
refl 2105
law 2115
subst 2114 7 9 244 2116
subst 2107 2108 2089 2113 2117
addS 6 1
law 2119
subst 2104 2105 2089 2118 2120
intro 2121
gen 2122
mp 2092 2102 2123
gen 2124
mp 12 2087 2125
intro 2126
+ 0 142
= 2128 142
imp 3 2129
all 2130
+ 0 0
= 2132 0
ind 3
add0 0
law 2135
mp 2133 2134 2136
+ 0 6
= 2138 1
s 2
s 2060
= 2141 142
refl 2140
law 2143
subst 2142 2 1 244 2144
addS 0 1
law 2146
subst 2139 2140 142 2145 2147
intro 2148
gen 2149
mp 2131 2137 2150
mp 4 2127 2151"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0)))))))) :=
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
