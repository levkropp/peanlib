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
= 22 1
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
imp 33 4
all 34
all 35"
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
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 0
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 7 109
imp 269 76
all 270
imp 271 76
* 94 17
+ 273 1
= 274 109
imp 275 76
imp 272 276
imp 277 76
imp 278 76
all 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
imp 262 164
+ 130 1
= 287 109
imp 288 76
imp 272 289
imp 290 76
imp 291 76
all 292
imp 293 76
imp 268 294
imp 295 76
imp 286 296
imp 297 76
imp 298 86
imp 285 299
all 300
all 301
all 302
all 303
= 0 0
imp 263 305
= 190 17
imp 307 76
all 308
imp 309 76
= 7 94
imp 311 76
all 312
imp 313 76
* 17 0
+ 315 1
= 316 0
imp 317 76
imp 314 318
imp 319 76
imp 320 76
all 321
imp 322 76
imp 310 323
imp 324 76
imp 306 325
imp 326 76
imp 263 164
+ 62 1
= 329 0
imp 330 76
imp 314 331
imp 332 76
imp 333 76
all 334
imp 335 76
imp 310 336
imp 337 76
imp 328 338
imp 339 76
= 274 0
imp 341 76
imp 272 342
imp 343 76
imp 344 76
all 345
imp 346 76
imp 268 347
imp 348 76
imp 264 349
imp 350 76
= 287 0
imp 352 76
imp 272 353
imp 354 76
imp 355 76
all 356
imp 357 76
imp 268 358
imp 359 76
imp 286 360
imp 361 76
imp 362 86
imp 351 363
= 94 0
imp 365 263
= 190 109
imp 367 76
all 368
imp 369 76
= 129 0
imp 371 76
imp 242 372
imp 373 76
imp 374 76
all 375
imp 376 76
imp 370 377
imp 378 76
imp 366 379
imp 380 76
imp 365 164
= 244 0
imp 383 76
imp 242 384
imp 385 76
imp 386 76
all 387
imp 388 76
imp 370 389
imp 390 76
imp 382 391
imp 392 76
imp 393 86
imp 381 394
all 395
all 364
all 397
hyp
spec 303 0 399
spec 398 5 400
spec 396 1 401
spec 364 0 402
mp 340 403 399
refl 0
law 405
intro 406
mp 306 399 407
* 5 0
+ 409 0
= 410 0
imp 411 76
imp 310 412
imp 413 76
spec 321 0 399
mp 310 399 399
+ 315 0
= 417 1
+ 0 0
add0 0
law 420
+ 1 0
= 417 422
mul0 5
law 424
refl 410
law 426
subst 423 409 0 425 427
subst 418 419 0 421 428
mp 411 416 429
intro 430
mp 414 415 431
intro 432
intro 433
mp 324 408 434
intro 435
mp 327 404 436
intro 437
gen 438
gen 439
intro 440
imp 262 76
mp 282 399 399
intro 443
intro 444
mp 284 399 445
intro 446
dne 447
= 0 17
imp 449 76
= 2 94
imp 451 76
all 452
imp 453 76
= 0 1
imp 455 76
imp 456 194
imp 84 457
spec 183 0 399
spec 458 17 459
spec 84 17 399
mp 454 460 461
subst 164 0 17 399 406
mp 262 399 463
intro 464
mp 450 462 465
mp 268 448 466
= 129 206
imp 468 76
imp 242 469
imp 470 76
imp 471 76
all 472
imp 473 76
imp 370 474
imp 475 76
imp 366 476
mp 475 399 399
intro 478
intro 479
mp 477 399 480
intro 481
dne 482
= 0 94
imp 484 76
= 2 109
imp 486 76
all 487
imp 488 76
spec 458 94 459
spec 84 94 399
mp 489 490 491
subst 164 0 94 399 406
mp 365 399 493
intro 494
mp 485 492 495
mp 370 483 496
= 94 17
imp 498 160
= 142 206
imp 500 76
all 501
imp 502 76
+ 233 5
= 504 206
imp 505 76
imp 503 506
imp 507 76
v n6
= 228 509
imp 510 76
all 511
imp 512 76
* 206 109
+ 514 17
= 515 509
imp 516 76
imp 513 517
imp 518 76
= 7 509
imp 520 76
all 521
imp 522 76
* 206 94
+ 524 1
= 525 509
imp 526 76
imp 523 527
imp 528 76
= 109 94
imp 530 251
imp 531 76
imp 529 532
imp 519 533
v n7
= 205 535
imp 536 76
all 537
imp 538 76
* 509 206
+ 540 94
= 541 535
imp 542 76
imp 539 543
imp 544 76
= 7 535
imp 546 76
all 547
imp 548 76
* 509 5
+ 550 1
= 551 535
imp 552 76
imp 549 553
imp 554 76
= 206 5
= 94 1
imp 557 76
imp 556 558
imp 559 76
imp 555 560
imp 545 561
all 562
v n8
= 228 564
imp 565 76
all 566
imp 567 76
* 535 509
+ 569 17
= 570 564
imp 571 76
imp 568 572
imp 573 76
= 7 564
imp 575 76
all 576
imp 577 76
* 535 5
+ 579 1
= 580 564
imp 581 76
imp 578 582
imp 583 76
= 509 5
imp 585 251
imp 586 76
imp 584 587
imp 574 588
all 589
all 590
v n9
= 228 592
imp 593 76
all 594
imp 595 76
* 564 94
+ 597 17
= 598 592
imp 599 76
imp 596 600
imp 601 76
= 7 592
imp 603 76
all 604
imp 605 76
* 564 5
+ 607 1
= 608 592
imp 609 76
imp 606 610
imp 611 76
imp 612 253
imp 602 613
all 614
all 615
all 616
v n10
= 234 618
imp 619 76
imp 232 620
imp 621 76
= 244 618
imp 623 76
imp 242 624
imp 625 76
imp 626 253
imp 622 627
all 628
all 629
all 630
all 631
spec 260 206 399
spec 632 109 633
spec 617 94 634
spec 591 5 635
spec 563 17 636
spec 534 1 637
mp 508 638 399
mp 471 639 399
mp 498 399 399
intro 641
intro 642
mp 499 640 643
intro 644
dne 645
intro 646
mp 468 399 399
intro 648
intro 649
mp 470 399 650
intro 651
dne 652
mp 468 647 653
intro 654
mp 242 399 399
intro 656
intro 657
mp 470 399 658
intro 659
dne 660
mp 242 655 661
intro 662
mp 471 663 399
mp 498 399 664
intro 665
gen 666
mp 473 497 667
intro 668
dne 669
intro 670
mp 275 399 399
intro 672
intro 673
mp 277 399 674
intro 675
dne 676
mp 275 671 677
intro 678
mp 272 399 399
intro 680
intro 681
mp 277 399 682
intro 683
dne 684
mp 272 679 685
intro 686
mp 278 687 399
mp 37 399 688
intro 689
gen 690
mp 280 467 691
intro 692
dne 693
mp 86 399 694
intro 695
= 1 5
mp 286 399 399
intro 698
intro 699
mp 297 399 700
intro 701
dne 702
mp 262 703 399
refl 1
law 705
subst 697 1 0 704 706
mp 264 399 399
intro 708
intro 709
mp 284 399 710
intro 711
dne 712
mp 262 713 399
subst 250 0 1 707 714
mp 86 399 715
intro 716
mp 442 696 717
intro 718
dne 719
intro 720
intro 721
gen 722
gen 723
gen 724
gen 725
mp 304 441 726
intro 727
= 206 166
imp 729 76
all 730
= 190 206
imp 732 76
all 733
imp 734 76
spec 195 109 399
= 190 227
imp 737 76
all 738
imp 739 76
= 190 204
imp 741 76
all 742
imp 743 76
= 205 5
imp 745 76
all 746
imp 747 76
imp 748 194
imp 744 749
imp 90 194
imp 310 751
all 752
spec 107 189 399
spec 753 141 754
spec 750 109 755
= 190 6
imp 757 76
all 758
imp 759 76
imp 84 760
spec 148 0 399
spec 761 17 762
mp 454 763 461
mp 740 756 764
mp 232 399 399
intro 766
intro 767
mp 237 399 768
intro 769
dne 770
mp 232 765 771
mp 735 736 772
= 109 17
imp 249 76
imp 774 775
imp 776 76
= 205 6
imp 778 76
all 779
imp 780 76
* 166 109
+ 782 94
= 783 509
imp 784 76
imp 781 785
imp 786 76
* 166 17
+ 788 5
= 789 509
imp 790 76
imp 146 791
imp 792 76
= 95 206
imp 794 76
all 795
imp 796 76
+ 206 1
= 798 94
imp 799 76
all 800
imp 801 76
+ 509 1
= 803 5
imp 804 76
all 805
imp 806 76
= 8 509
imp 808 76
all 809
imp 810 76
= 206 1
imp 811 812
imp 807 813
spec 187 109 399
spec 814 17 815
= 228 141
imp 817 76
all 818
imp 819 76
* 6 94
+ 821 17
= 822 535
+ 51 109
= 824 535
= 8 109
imp 826 76
all 827
imp 828 76
imp 825 829
imp 823 830
imp 820 831
= 205 227
imp 833 76
all 834
imp 835 76
* 141 5
+ 837 94
= 838 564
* 141 1
+ 840 206
= 841 564
imp 842 177
imp 839 843
imp 836 844
all 845
+ 207 1
= 847 204
imp 848 76
all 849
imp 850 76
* 227 5
+ 852 109
= 853 592
* 227 1
+ 855 17
= 856 592
imp 857 177
imp 854 858
imp 851 859
all 860
all 861
= 213 618
= 216 618
imp 864 177
imp 863 865
imp 211 866
all 867
all 868
all 869
v n11
= 213 871
= 216 871
imp 873 177
imp 872 874
imp 211 875
all 876
all 877
all 878
all 879
spec 225 509 399
spec 880 1 881
spec 870 5 882
spec 862 94 883
spec 846 17 884
spec 832 109 885
mp 146 886 399
mp 790 887 399
mp 784 888 399
mp 802 816 889
= 847 141
imp 891 76
all 892
imp 893 76
* 6 206
+ 895 109
= 896 535
+ 51 17
= 898 535
imp 899 811
imp 897 900
imp 894 901
s 509
+ 903 1
= 904 227
imp 905 76
all 906
imp 907 76
+ 837 206
= 909 564
+ 840 94
= 911 564
imp 912 177
imp 910 913
imp 908 914
all 915
s 535
+ 917 1
= 918 204
imp 919 76
all 920
imp 921 76
+ 852 509
= 923 592
imp 924 858
imp 922 925
all 926
all 927
spec 870 94 882
spec 928 5 929
spec 916 109 930
spec 902 17 931
mp 781 932 399
mp 784 933 399
mp 790 934 399
mp 797 890 935
mp 774 399 936
+ 782 5
= 783 938
+ 1 109
= 940 42
imp 941 774
+ 1 206
= 943 13
imp 944 556
all 945
spec 46 94 399
spec 946 5 947
spec 942 782 948
= 896 1
= 535 1
= 822 898
= 1 206
refl 109
law 954
subst 953 109 17 936 955
refl 789
law 957
subst 952 17 109 956 958
= 1 822
subst 960 789 509 399 958
subst 951 789 938 959 961
subst 950 509 938 962 399
mp 939 949 963
mp 249 937 964
intro 965
intro 966
mp 790 399 399
intro 968
intro 969
mp 792 399 970
intro 971
dne 972
mp 790 967 973
intro 974
mp 146 399 399
intro 976
intro 977
mp 792 399 978
intro 979
dne 980
mp 146 975 981
intro 982
= 228 5
imp 984 76
all 985
imp 986 76
* 1 94
+ 988 17
= 989 535
imp 990 76
imp 987 991
imp 992 76
subst 993 206 166 399 399
mp 793 983 994
intro 995
mp 784 399 399
intro 997
intro 998
mp 786 399 999
intro 1000
dne 1001
mp 784 996 1002
intro 1003
mp 781 399 399
intro 1005
intro 1006
mp 786 399 1007
intro 1008
dne 1009
mp 781 1004 1010
intro 1011
= 847 5
imp 1013 76
all 1014
imp 1015 76
* 1 206
+ 1017 109
= 1018 535
imp 1019 76
imp 1016 1020
imp 1021 76
subst 1022 206 166 399 399
mp 787 1012 1023
mp 777 399 1024
intro 1025
gen 1026
mp 731 773 1027
intro 1028
dne 1029
intro 1030
intro 1031
gen 1032
gen 1033
gen 1034
gen 1035
gen 1036
gen 1037
mp 261 728 1038
intro 1039
* 207 17
+ 1041 109
s 1042
+ 1043 1
= 1044 1042
imp 1045 76
all 1046
imp 1047 76
spec 154 213 399
* 207 5
+ 1050 94
+ 1051 1
= 1052 1042
imp 1053 76
all 1054
imp 1055 76
= 1044 1051
imp 1057 76
all 1058
imp 1059 76
* 903 94
+ 1061 206
s 1062
+ 1063 1
* 903 17
+ 1065 109
= 1064 1066
imp 1067 76
all 1068
imp 1069 76
+ 1066 1
= 1071 5
imp 1072 76
all 1073
imp 1074 76
= 1064 5
imp 1076 76
all 1077
imp 1078 76
imp 1075 1079
imp 1070 1080
* 917 109
+ 1082 509
s 1083
+ 1084 1
= 1085 17
imp 1086 76
all 1087
imp 1088 76
= 1085 5
imp 1090 76
all 1091
imp 1092 76
imp 90 1093
imp 1089 1094
all 1095
s 213
spec 107 1097 399
spec 1096 216 1098
spec 1081 213 1099
+ 1041 207
+ 1101 1
= 1102 1051
imp 1103 76
all 1104
imp 1105 76
= 1044 1101
imp 1107 76
all 1108
imp 1109 76
+ 1061 903
= 1064 1111
imp 1112 76
all 1113
imp 1114 76
+ 1111 1
= 1116 5
imp 1117 76
all 1118
imp 1119 76
imp 1120 1079
imp 1115 1121
+ 212 204
spec 1096 1123 1098
spec 1122 216 1124
+ 1041 204
+ 1126 1
= 1127 1101
imp 1128 76
all 1129
imp 1130 76
= 1044 1126
imp 1132 76
all 1133
imp 1134 76
+ 1061 207
= 1064 1136
imp 1137 76
all 1138
imp 1139 76
+ 1136 1
= 1141 5
imp 1142 76
all 1143
imp 1144 76
imp 1145 1079
imp 1140 1146
+ 212 227
spec 1096 1148 1098
spec 1147 1123 1149
= 1097 1148
= 1043 1
imp 1152 1079
spec 92 1097 399
spec 1153 1148 1154
= 1 1126
addS 212 94
law 1157
refl 1148
law 1159
subst 1156 1148 1097 1158 1160
mp 1151 1155 1161
mp 1135 1150 1162
+ 1041 1
= 1164 1041
imp 1165 76
all 1166
imp 1167 76
+ 1061 1
= 1169 1061
imp 1170 76
all 1171
imp 1172 76
+ 1061 5
= 1141 1174
imp 1175 76
all 1176
imp 1177 76
imp 1016 1178
imp 1173 1179
+ 1082 1
= 1181 1082
imp 1182 76
all 1183
imp 1184 76
+ 1082 17
+ 1186 1
+ 1082 5
= 1187 1188
imp 1189 76
all 1190
imp 1191 76
imp 90 1192
imp 1185 1193
all 1194
s 564
* 1196 206
+ 1197 1
= 1198 94
imp 1199 76
all 1200
imp 1201 76
+ 1197 17
+ 1203 1
= 1204 117
imp 1205 76
all 1206
imp 1207 76
imp 90 1208
imp 1202 1209
all 1210
all 1211
spec 126 212 399
spec 1212 212 1213
spec 1195 227 1214
spec 1180 204 1215
spec 79 212 399
mp 1168 1216 1217
mp 211 1218 399
mp 1131 1163 1219
mp 1110 1125 1220
+ 1050 1
= 1222 1051
imp 1223 76
all 1224
imp 1225 76
= 1102 1050
imp 1227 76
all 1228
imp 1229 76
= 1116 1065
imp 1231 76
all 1232
imp 1233 76
+ 1065 1
= 1235 5
imp 1236 76
all 1237
imp 1238 76
imp 1239 1120
imp 1234 1240
+ 1082 917
+ 1242 1
= 1243 17
imp 1244 76
all 1245
imp 1246 76
= 1243 5
imp 1248 76
all 1249
imp 1250 76
imp 90 1251
imp 1247 1252
all 1253
spec 107 1123 399
spec 1254 215 1255
spec 1241 216 1256
* 207 141
+ 1258 1
= 1259 1050
imp 1260 76
all 1261
imp 1262 76
= 1102 1258
imp 1264 76
all 1265
imp 1266 76
* 903 227
= 1116 1268
imp 1269 76
all 1270
imp 1271 76
+ 1268 1
= 1273 5
imp 1274 76
all 1275
imp 1276 76
imp 1277 1120
imp 1272 1278
* 204 6
spec 1254 1280 1255
spec 1279 215 1281
= 1123 1280
= 1101 1
imp 1284 1120
spec 92 1123 399
spec 1285 1280 1286
= 1 1258
mulS 204 5
law 1289
refl 1280
law 1291
subst 1288 1280 1123 1290 1292
mp 1283 1287 1293
mp 1267 1282 1294
= 847 207
imp 1296 76
all 1297
imp 1298 76
= 904 903
imp 1300 76
all 1301
imp 1302 76
* 903 5
= 1273 1304
imp 1305 76
all 1306
imp 1307 76
imp 987 1308
imp 1303 1309
= 918 917
imp 1311 76
all 1312
imp 1313 76
* 917 17
+ 1315 1
* 917 5
= 1316 1317
imp 1318 76
all 1319
imp 1320 76
imp 90 1321
imp 1314 1322
all 1323
+ 1196 1
= 1325 94
imp 1326 76
all 1327
imp 1328 76
* 1196 17
+ 1330 1
= 1331 130
imp 1332 76
all 1333
imp 1334 76
imp 90 1335
imp 1329 1336
all 1337
all 1338
spec 139 204 399
spec 1339 204 1340
spec 1324 6 1341
spec 1310 1 1342
spec 79 204 399
mp 1299 1343 1344
mp 159 1345 399
mp 1263 1295 1346
mp 1230 1257 1347
= 216 216
spec 1224 17 399
refl 216
law 1351
mp 1349 1350 1352
intro 1353
mp 1226 1348 1354
mp 1106 1221 1355
mp 1060 1100 1356
= 216 213
= 1051 1
imp 1359 1075
spec 92 216 399
spec 1360 213 1361
= 1 1042
refl 213
law 1364
subst 1363 213 206 399 1365
subst 1359 206 213 1366 399
mp 1358 1362 1367
mp 1056 1357 1368
mp 1048 1049 1369
intro 1370
imp 177 76
spec 202 1 399
spec 201 5 1373
mp 1372 1374 399
mp 159 1371 1375
intro 1376
dne 1377
intro 1378
intro 1379
intro 1380
gen 1381
gen 1382
gen 1383
gen 1384
gen 1385
gen 1386
mp 226 1040 1387
intro 1388
imp 697 76
spec 183 1 399
spec 182 5 1391
imp 103 76
= 8 94
imp 1394 76
all 1395
imp 1396 76
imp 1393 1397
spec 179 5 399
spec 1398 1 1399
mp 173 1400 399
mp 177 1392 1401
imp 250 103
spec 92 5 399
spec 1403 1 1404
subst 697 1 5 399 706
mp 86 1405 1406
mp 90 399 1407
intro 1408
mp 1390 1402 1409
intro 1410
gen 1411
gen 1412
mp 203 1389 1413
intro 1414
spec 171 1 399
imp 194 456
spec 162 0 399
spec 1417 1 1418
mp 194 1419 399
subst 697 1 0 399 706
mp 455 1420 1421
intro 1422
mp 165 1416 1423
intro 1424
gen 1425
mp 196 1415 1426
intro 1427
= 142 17
imp 1429 76
all 1430
imp 1431 76
spec 154 5 399
= 228 17
imp 1434 76
all 1435
imp 1436 76
imp 90 987
imp 1437 1438
= 205 17
imp 1440 76
all 1441
imp 1442 76
imp 90 748
imp 1443 1444
all 1445
spec 107 6 399
spec 1446 1 1447
spec 1439 5 1448
imp 251 987
imp 103 1450
spec 183 5 399
spec 1451 1 1452
mp 90 1453 399
mp 160 1454 399
mp 159 1449 1455
mp 177 1456 399
mp 1432 1433 1457
intro 1458
dne 1459
intro 1460
intro 1461
gen 1462
gen 1463
mp 188 1428 1464
intro 1465
mp 165 1416 399
= 205 94
imp 1468 76
all 1469
imp 1470 76
spec 1469 1 399
+ 204 5
= 1473 1
= 1 94
= 1 115
refl 117
law 1477
subst 1476 117 17 399 1478
refl 17
law 1480
subst 1475 17 117 1479 1481
= 1473 110
= 1 17
refl 5
law 1485
subst 1484 5 166 399 1486
+ 1 94
+ 189 1488
+ 94 166
+ 109 6
= 1 1491
= 1491 1
+ 94 190
+ 189 5
+ 109 1495
= 1496 1
+ 189 95
+ 109 5
+ 189 1499
= 1500 190
= 110 940
spec 15 94 399
spec 1502 1 1503
refl 1498
law 1505
subst 1501 95 1488 1504 1506
+ 109 190
+ 189 110
= 1508 1509
+ 206 8
+ 5 798
= 1511 1512
all 1513
spec 34 94 399
spec 1514 189 1515
spec 1510 1 1516
subst 1497 1498 1489 1507 1517
= 1491 110
= 6 1
+ 1 189
spec 15 1 399
spec 14 189 1522
+ 5 189
= 1 1524
= 1524 1
s 422
+ 5 0
s 1528
= 1529 166
add0 1
law 1531
refl 1527
law 1533
subst 1530 422 1 1532 1534
addS 1 0
law 1536
subst 1526 1527 166 1535 1537
refl 1521
law 1539
subst 1525 1521 166 1538 1540
subst 1520 1521 190 1523 1541
refl 1490
law 1543
subst 1519 166 190 1542 1544
subst 1493 1494 1489 1518 1545
subst 1492 1490 1489 1546 1544
+ 189 94
+ 1548 1
+ 189 109
+ 1550 5
= 1551 1
+ 1550 1
= 1553 1509
+ 1495 1
+ 189 8
= 1555 1556
all 1557
spec 23 189 399
spec 1558 94 1559
spec 1554 1 1560
subst 1552 1498 1489 1507 1561
= 1473 13
= 204 1
+ 94 189
spec 1502 189 1503
+ 109 189
= 1 1567
= 1567 1
+ 94 0
s 1570
+ 109 0
s 1572
= 1573 166
add0 94
law 1575
refl 1571
law 1577
subst 1574 1570 94 1576 1578
addS 94 0
law 1580
subst 1569 1571 227 1579 1581
refl 1565
law 1583
subst 1568 1565 227 1582 1584
subst 1564 1565 1548 1566 1585
refl 228
law 1587
subst 1563 227 1548 1586 1588
subst 1474 1549 1489 1562 1589
subst 1474 1489 1490 1547 1590
subst 1483 166 5 1487 1591
subst 1474 117 17 1482 1592
mp 1434 1472 1593
intro 1594
mp 1471 399 1595
intro 1596
gen 1597
mp 169 1467 1598
intro 1599
dne 1600
mp 1437 399 1601
intro 1602
= 94 95
= 1 1570
+ 17 0
add0 17
law 1607
refl 1606
law 1609
subst 1605 1606 17 1608 1610
subst 1604 0 1 1421 1611
subst 557 25 5 399 1612
mp 37 399 1613
intro 1614
dne 1615
mp 1437 399 1616
intro 1617
mp 165 1603 1618
intro 1619
dne 1620
mp 1437 399 1621
intro 1622
gen 1623
mp 89 399 1624
intro 1625
dne 1626
intro 1627
intro 1628
gen 1629
gen 1630
mp 184 1466 1631
intro 1632
imp 159 76
= 8 141
imp 1635 76
all 1636
imp 1637 76
imp 1634 1638
all 1639
imp 179 1640
all 1641
imp 84 76
= 8 0
imp 1644 76
all 1645
imp 1646 76
imp 1643 1647
all 1648
ind 179
spec 84 1 399
mp 84 399 1651
intro 1652
dne 1653
intro 1654
gen 1655
mp 1649 1650 1656
= 25 227
imp 1658 76
all 1659
imp 1660 76
= 8 204
imp 1662 76
all 1663
imp 1664 76
spec 148 1 399
spec 147 17 1666
= 110 5
imp 1668 76
all 1669
imp 1670 76
imp 1671 76
imp 1672 829
spec 1673 1 399
imp 1671 781
spec 148 17 399
spec 1675 1 1676
mp 103 1677 399
subst 748 166 5 1487 1678
mp 1437 399 1679
intro 1680
mp 1393 1674 1681
mp 1397 1667 1682
subst 1665 166 5 1487 1683
mp 1661 399 1684
intro 1685
gen 1686
mp 169 1467 1687
intro 1688
dne 1689
mp 1638 399 1690
intro 1691
= 8 227
imp 1693 76
all 1694
imp 1695 76
spec 84 6 399
subst 1696 0 1 1421 1697
mp 1638 399 1698
intro 1699
mp 165 1692 1700
intro 1701
dne 1702
intro 1703
gen 1704
intro 1705
gen 1706
mp 1642 1657 1707
mp 180 1633 1708
intro 1709
= 166 0
imp 1711 76
= 6 166
imp 1713 76
all 1714
imp 1715 76
imp 1712 1716
imp 171 1717
all 1718
imp 305 76
= 0 166
imp 1721 76
all 1722
imp 1723 76
imp 1720 1724
ind 171
mp 305 399 406
intro 1727
dne 1728
intro 1729
mp 1725 1726 1730
= 166 166
spec 1714 1 399
refl 166
law 1734
mp 1732 1733 1735
intro 1736
intro 1737
intro 1738
gen 1739
mp 1719 1731 1740
mp 172 1710 1741
intro 1742
mp 159 1449 399
spec 92 1 399
spec 91 5 1745
subst 1484 5 1 399 1486
mp 697 1746 1747
mp 177 1744 1748
mp 1432 1433 1749
intro 1750
intro 1751
gen 1752
gen 1753
mp 163 1743 1754
intro 1755
nz 1
law 1757
+ 5 166
= 1759 1528
+ 1 6
= 1761 422
= 6 0
imp 1762 1763
+ 1 141
= 1765 13
= 141 5
imp 1766 1767
all 1768
spec 46 166 399
spec 1769 0 1770
spec 1764 5 1771
+ 17 6
= 1773 1
+ 141 5
= 1775 1
= 1 1606
add0 5
law 1778
refl 1528
law 1780
subst 1777 1528 5 1779 1781
subst 1776 5 1528 1782 399
+ 189 13
= 1 1775
+ 189 17
+ 1786 5
= 1787 1
+ 189 18
= 1789 190
= 25 42
spec 15 5 399
spec 1791 1 1792
refl 1556
law 1794
subst 1790 8 13 1793 1795
+ 1786 1
+ 189 25
= 1797 1798
spec 1558 5 1559
spec 1799 1 1800
subst 1788 1556 1784 1796 1801
= 1775 13
= 141 1
spec 1791 189 1792
+ 17 189
= 1 1806
= 1806 1
s 1606
= 1809 166
refl 1529
law 1811
subst 1810 1528 5 1779 1812
addS 5 0
law 1814
subst 1808 1529 6 1813 1815
refl 1524
law 1817
subst 1807 1524 6 1816 1818
subst 1804 1524 1495 1805 1819
refl 7
law 1821
subst 1803 6 1495 1820 1822
subst 1776 1555 1784 1802 1823
subst 1785 7 1784 1824 1822
+ 5 190
+ 17 1495
= 1827 1
+ 17 190
= 1829 1798
+ 94 8
+ 5 95
= 1831 1832
all 1833
spec 34 5 399
spec 1834 189 1835
spec 1830 1 1836
subst 1828 1556 1784 1796 1837
= 1773 25
refl 1759
law 1840
subst 1839 166 190 1542 1841
subst 1774 1826 1784 1838 1842
subst 1774 1784 7 1825 1843
subst 1774 7 1528 1783 1844
mp 1760 1772 1845
mp 1711 1758 1846
mp 76 399 1847
intro 1848
gen 1849
mp 152 399 1850
intro 1851
dne 1852
intro 1853
gen 1854
mp 155 1756 1855
intro 1856
spec 818 1 399
+ 227 5
= 1859 166
= 1 117
refl 25
law 1862
subst 1861 25 5 399 1863
subst 1484 5 25 1864 1486
= 1859 1
+ 189 42
s 25
s 117
= 1 1869
= 1869 1
+ 42 189
+ 5 94
+ 1873 189
= 1874 1
+ 1 1786
= 1826 1556
spec 34 1 399
spec 33 189 1878
spec 1877 17 1879
+ 1 1806
+ 5 1565
= 1882 8
= 95 1488
spec 15 17 399
spec 1884 189 1885
refl 1881
law 1887
subst 1883 1806 1786 1886 1888
+ 1873 1
= 1890 1832
spec 23 1 399
spec 22 17 1892
spec 1891 189 1893
subst 1875 1881 1876 1889 1894
subst 1875 1876 1867 1880 1895
s 42
= 1 1874
+ 42 0
s 1899
+ 1873 0
s 1901
= 1902 166
add0 42
law 1904
refl 1900
law 1906
subst 1903 1899 42 1905 1907
addS 42 0
law 1909
subst 1875 1900 1897 1908 1910
refl 1872
law 1912
subst 1898 1872 1897 1911 1913
= 1869 166
spec 1884 1 1885
refl 1868
law 1917
subst 1915 25 42 1916 1918
subst 1871 1897 1872 1914 1919
subst 1871 1872 1867 1896 1920
subst 1870 1868 1867 1921 1918
+ 1548 5
= 1923 1
+ 189 117
= 1925 190
refl 1798
law 1927
subst 1926 25 42 1916 1928
= 1549 1498
spec 1558 17 1559
spec 1930 1 1931
subst 1924 1798 1867 1929 1932
= 1859 13
= 227 1
= 1 1565
= 1565 1
= 1571 166
refl 1809
law 1939
subst 1938 1606 17 1608 1940
addS 17 0
law 1942
subst 1937 1809 141 1941 1943
refl 1806
law 1945
subst 1936 1806 141 1944 1946
subst 1935 1806 1786 1886 1947
refl 142
law 1949
subst 1934 141 1786 1948 1950
subst 1866 1797 1867 1933 1951
subst 1866 1867 1868 1922 1952
subst 1860 25 5 1865 1953
mp 143 1858 1954
intro 1955
mp 820 399 1956
intro 1957
gen 1958
mp 89 399 1959
intro 1960
dne 1961
intro 1962
gen 1963
gen 1964
mp 149 1857 1965
intro 1966
= 525 128
imp 1968 76
all 1969
imp 1970 76
* 509 109
+ 1972 1
= 1973 524
imp 1974 76
all 1975
imp 1976 76
* 5 94
* 109 1
+ 1978 1979
+ 524 1980
= 1981 128
spec 1975 1980 399
* 17 109
+ 1984 57
+ 1972 1985
= 1986 988
+ 206 5
+ 509 17
= 1 1989
refl 1988
law 1991
subst 1990 1988 109 399 1992
subst 953 109 1988 1993 955
* 1989 5
+ 1984 1995
+ 1972 1996
* 1989 1
= 1997 1998
= 1 1499
refl 95
law 2001
subst 2000 95 17 399 2002
subst 1475 17 95 2003 1481
= 1997 1
* 94 206
+ 1978 2006
+ 1017 2007
+ 57 2008
* 1988 95
* 1989 1499
= 1 2011
= 2011 1
+ 5 206
* 2014 1488
+ 17 509
+ 5 109
* 2016 2017
= 2018 1
+ 57 1978
+ 1017 2006
+ 2020 2021
* 5 17
+ 2023 1984
* 5 509
* 109 509
+ 2025 2026
+ 2024 2027
= 2028 1
+ 1978 2021
+ 57 2030
+ 1984 2027
+ 2023 2032
+ 2023 1
= 2033 2034
+ 2025 1
+ 1984 2036
+ 1984 1
+ 2025 2038
= 2037 2039
+ 2006 8
+ 2006 1
+ 5 2042
= 2041 2043
all 2044
spec 34 1978 399
spec 2045 1017 2046
spec 2040 2006 2047
refl 2031
law 2049
subst 2035 2030 2008 2048 2050
+ 2024 1
+ 2023 2038
= 2052 2053
* 17 94
+ 2055 5
+ 2056 1
+ 2055 8
= 2057 2058
all 2059
spec 23 57 399
spec 2060 1978 2061
spec 2054 2021 2062
subst 2029 2031 2009 2051 2063
* 5 1488
* 206 1488
+ 2065 2066
* 17 2017
* 509 2017
+ 2068 2069
= 2070 1
+ 2020 2066
+ 2024 2069
= 2073 2052
= 2069 1
* 206 1
+ 2076 524
+ 550 1972
= 2078 1
+ 1017 524
+ 2025 1972
= 2081 2036
* 509 1
* 1 509
= 2083 2084
spec 59 206 399
spec 2085 94 2086
refl 2080
law 2088
subst 2082 524 2006 2087 2089
+ 1 1972
= 2078 2091
spec 2085 1 2086
refl 2077
law 2094
subst 2092 2076 1017 2093 2095
subst 2079 2080 2021 2090 2096
* 509 8
+ 550 2083
= 2098 2099
* 535 8
* 535 1
+ 579 2102
= 2101 2103
all 2104
spec 67 206 399
spec 2105 1 2106
spec 2100 94 2107
subst 2075 2077 2021 2097 2108
refl 2072
law 2110
subst 2074 2066 2021 2109 2111
+ 1 2069
= 2070 2113
= 2068 1
+ 52 1978
+ 62 1984
+ 1 1984
= 2117 2118
* 1 17
= 63 2120
spec 59 5 399
spec 2121 1 2122
refl 2116
law 2124
subst 2119 52 57 2123 2125
* 94 8
* 94 1
+ 130 2128
= 2127 2129
all 2130
spec 67 5 399
spec 2131 1 2132
spec 65 94 2133
subst 2115 2116 2020 2126 2134
refl 2067
law 2136
subst 2114 2065 2020 2135 2137
subst 2071 2072 2022 2112 2138
* 2016 1
+ 63 2083
= 2140 2141
* 117 1
+ 2128 52
= 2143 2144
all 2145
spec 73 5 399
spec 2146 206 2147
spec 2142 1488 2148
subst 2019 2067 2022 2139 2149
subst 2019 2022 2009 2064 2150
* 2014 95
* 2016 1499
= 2153 2140
refl 2152
law 2155
subst 2154 95 1488 1504 2156
* 1 1499
= 2011 2158
+ 1 509
= 803 2160
spec 15 206 399
spec 2161 5 2162
refl 2010
law 2164
subst 2159 1988 2014 2163 2165
subst 2013 2152 2015 2157 2166
subst 2013 2015 2009 2151 2167
subst 2012 2010 2009 2168 2165
+ 1017 1978
+ 57 2170
+ 2006 2171
+ 2025 1984
+ 2023 2173
+ 2026 2174
= 2175 1
+ 2006 2170
+ 57 2177
+ 2026 2173
+ 2023 2179
= 2180 2034
= 2179 1
+ 2006 1978
+ 1017 2183
+ 2026 1984
+ 2025 2185
= 2186 2036
+ 2026 1
+ 1 2026
= 2188 2189
spec 15 2006 399
spec 2190 1978 2191
refl 2184
law 2193
subst 2187 2183 2007 2192 2194
+ 2026 2036
+ 2025 2188
= 2196 2197
* 206 535
+ 2199 8
+ 2199 1
+ 5 2201
= 2200 2202
all 2203
spec 34 2006 399
spec 2204 1017 2205
spec 2198 1978 2206
subst 2182 2184 2008 2195 2207
refl 2178
law 2209
subst 2181 2177 2008 2208 2210
+ 2026 2034
+ 2023 2188
= 2212 2213
spec 2204 57 2205
spec 2214 2170 2215
subst 2176 2178 2009 2211 2216
* 1988 1
+ 1978 2218
+ 2006 2219
+ 2026 1996
= 2221 2188
= 1996 1
+ 57 1017
+ 1978 2224
+ 2023 2025
+ 1984 2226
= 2227 1
+ 1978 1017
+ 57 2229
+ 1984 2025
+ 2023 2231
= 2232 2034
= 2038 2118
spec 15 1978 399
spec 2234 1017 2235
refl 2230
law 2237
subst 2233 2229 2170 2236 2238
+ 1984 2034
= 2240 2053
spec 2045 57 2046
spec 2241 1017 2242
subst 2228 2230 2171 2239 2243
= 1996 2038
= 1995 1
* 2014 1
* 2016 5
= 2248 1
+ 52 2076
+ 62 550
= 2251 1
+ 57 2076
+ 2023 550
= 2254 2034
refl 2253
law 2256
subst 2255 2076 1017 2093 2257
+ 1 550
= 2251 2259
refl 2250
law 2261
subst 2260 52 57 2123 2262
subst 2252 2253 2224 2258 2263
spec 2142 1 2148
subst 2249 2250 2224 2264 2265
= 1995 57
refl 2218
law 2268
subst 2267 1988 2014 2163 2269
subst 2246 2247 2224 2266 2270
refl 2219
law 2272
subst 2245 2218 2224 2271 2273
subst 2223 2225 2171 2244 2274
refl 2220
law 2276
subst 2222 2219 2171 2275 2277
+ 1 1996
= 1997 2279
+ 524 2219
refl 2281
law 2282
subst 2280 524 2006 2087 2283
subst 2005 2220 2172 2278 2284
subst 2005 2172 2009 2217 2285
subst 2005 2009 2010 2169 2286
subst 1999 95 17 2004 2287
subst 1987 1988 109 1994 2288
mp 1982 1983 2289
intro 2290
mp 1977 399 2291
intro 2292
gen 2293
mp 98 399 2294
intro 2295
dne 2296
mp 1971 399 2297
intro 2298
gen 2299
mp 113 399 2300
intro 2301
dne 2302
intro 2303
intro 2304
gen 2305
gen 2306
gen 2307
gen 2308
mp 140 1967 2309
intro 2310
+ 206 94
+ 2312 1
= 2313 115
imp 2314 76
all 2315
imp 2316 76
+ 509 109
+ 2318 1
= 2319 2312
imp 2320 76
all 2321
imp 2322 76
+ 2312 8
= 2324 115
spec 2321 8 399
+ 2318 18
= 2327 1488
+ 1989 1
= 2327 2329
= 2327 1
+ 94 206
+ 5 2332
+ 1 2333
+ 1988 95
+ 1989 1499
= 1 2336
= 2336 1
+ 2014 1488
+ 2016 2017
= 2340 1
+ 1 2332
+ 5 2342
spec 1834 1 1835
spec 32 2332 2344
+ 206 1488
+ 5 2346
+ 509 2017
+ 17 2348
= 2349 25
= 2348 1
+ 1 2312
+ 5 2318
= 2353 8
spec 2161 94 2162
refl 2352
law 2356
subst 2354 2312 2332 2355 2357
+ 509 8
+ 5 803
= 2359 2360
+ 535 8
+ 535 1
+ 5 2363
= 2362 2364
all 2365
spec 34 206 399
spec 2366 1 2367
spec 2361 94 2368
subst 2351 2352 2342 2358 2369
refl 2347
law 2371
subst 2350 2346 2342 2370 2372
+ 2016 1
+ 17 803
= 2374 2375
+ 117 1
= 2377 1831
all 2378
spec 23 5 399
spec 2379 206 2380
spec 2376 1488 2381
subst 2341 2347 2343 2373 2382
subst 2341 2343 2334 2345 2383
+ 2014 95
+ 2016 1499
= 2386 2374
refl 2385
law 2388
subst 2387 95 1488 1504 2389
+ 1 1499
= 2336 2391
refl 2335
law 2393
subst 2392 1988 2014 2163 2394
subst 2338 2385 2339 2390 2395
subst 2338 2339 2334 2384 2396
subst 2337 2335 2334 2397 2394
+ 2332 13
+ 109 509
+ 5 17
+ 2400 2401
= 2402 1
+ 1 2014
+ 94 2404
+ 5 2016
+ 109 2406
= 2407 1
+ 94 2014
+ 1 2409
+ 109 2016
+ 5 2411
= 2412 8
+ 109 25
+ 17 110
= 2414 2415
spec 1514 5 1515
spec 2416 206 2417
refl 2410
law 2419
subst 2413 2409 2333 2418 2420
+ 109 8
+ 5 110
= 2422 2423
spec 1514 1 1515
spec 2424 2014 2425
subst 2408 2410 2334 2421 2426
+ 206 13
+ 94 2428
+ 509 2401
+ 109 2430
= 2431 110
= 2430 1
+ 1 1988
+ 5 1989
= 2435 8
refl 2434
law 2437
subst 2436 1988 2014 2163 2438
spec 2361 5 2368
subst 2433 2434 2404 2439 2440
refl 2429
law 2442
subst 2432 2428 2404 2441 2443
+ 2400 1
+ 109 803
= 2445 2446
+ 1988 1
= 2448 1511
all 2449
spec 23 94 399
spec 2450 206 2451
spec 2447 13 2452
subst 2403 2429 2405 2444 2453
subst 2403 2405 2334 2427 2454
+ 2332 8
+ 2400 18
= 2457 2445
refl 2456
law 2459
subst 2458 8 13 1793 2460
+ 1 18
= 2327 2462
refl 2324
law 2464
subst 2463 2312 2332 2355 2465
subst 2331 2456 2399 2461 2466
subst 2331 2399 2334 2455 2467
subst 2331 2334 2335 2398 2468
subst 2330 95 17 2004 2469
subst 2328 1988 109 1994 2470
mp 2325 2326 2471
intro 2472
mp 2323 399 2473
intro 2474
gen 2475
mp 98 399 2476
intro 2477
dne 2478
mp 2317 399 2479
intro 2480
gen 2481
mp 113 399 2482
intro 2483
dne 2484
intro 2485
intro 2486
gen 2487
gen 2488
gen 2489
gen 2490
mp 127 2311 2491
intro 2492
= 110 17
imp 2494 76
all 2495
imp 2496 76
= 2422 17
spec 800 8 399
+ 206 18
= 2500 1
= 2500 13
= 1 109
+ 206 17
= 1 2504
refl 1499
law 2506
subst 2505 1499 94 399 2507
refl 94
law 2509
subst 2503 94 1499 2508 2510
+ 1 2017
+ 1499 1
+ 2504 5
= 1 2514
= 2514 1
+ 2017 1
+ 17 206
+ 2518 5
= 2519 1
+ 5 940
spec 32 109 2344
+ 17 1988
= 2523 25
= 798 943
spec 15 109 399
spec 2525 1 2526
refl 2423
law 2528
subst 2524 110 940 2527 2529
+ 2518 1
+ 17 798
= 2531 2532
spec 2379 109 2380
spec 2533 1 2534
subst 2520 2423 2521 2530 2535
subst 2520 2521 2512 2522 2536
= 2514 13
spec 2525 5 2526
refl 2513
law 2540
subst 2538 1499 2017 2539 2541
subst 2516 2517 2512 2537 2542
subst 2515 2513 2512 2543 2541
+ 109 13
+ 206 2401
= 2546 1
+ 5 2504
= 2548 8
refl 2391
law 2550
subst 2549 1499 2017 2539 2551
all 2361
spec 34 109 399
spec 2553 1 2554
spec 1513 5 2555
subst 2547 2391 2512 2552 2556
= 2500 798
refl 2422
law 2559
subst 2558 8 13 1793 2560
subst 2501 2545 2512 2557 2561
subst 2501 2512 2513 2544 2562
subst 2502 1499 94 2511 2563
subst 2501 95 17 2004 2564
mp 2498 2499 2565
intro 2566
mp 802 399 2567
intro 2568
gen 2569
mp 98 399 2570
intro 2571
dne 2572
mp 2497 399 2573
intro 2574
gen 2575
mp 98 399 2576
intro 2577
dne 2578
intro 2579
intro 2580
gen 2581
gen 2582
gen 2583
mp 108 2493 2584
intro 2585
= 1528 1
spec 88 0 399
= 1606 1
subst 2589 5 1 399 1779
mp 2587 2588 2590
intro 2591
intro 2592
gen 2593
gen 2594
mp 93 2586 2595
intro 2596
spec 82 1 399
spec 3 1 399
mp 3 2598 2599
intro 2600
gen 2601
mp 85 2597 2602
intro 2603
= 422 1
spec 77 0 399
mp 2605 2606 1532
intro 2607
gen 2608
mp 80 2604 2609
intro 2610
+ 94 17
* 2612 5
= 2613 1
* 1 18
* 5 2612
= 2616 1
+ 2120 57
+ 1978 2023
= 2619 1
+ 63 57
+ 130 2023
= 2622 287
spec 59 1 399
spec 58 5 2624
refl 2621
law 2626
subst 2623 57 52 2625 2627
+ 1 2023
= 2619 2629
spec 58 17 2624
refl 2618
law 2632
subst 2630 2120 63 2631 2633
subst 2620 2621 70 2628 2634
* 5 95
+ 1978 52
= 2636 2637
spec 67 1 399
spec 66 17 2639
spec 2638 5 2640
subst 2617 2618 70 2635 2641
* 2612 1
* 1 2612
= 2643 2644
spec 59 18 399
spec 2645 1 2646
subst 2614 2615 70 2642 2647
gen 2648
gen 2649
gen 2650
mp 74 2611 2651
intro 2652
* 17 1759
* 17 166
+ 62 2655
= 2654 2656
imp 65 2657
all 2658
* 5 422
+ 52 409
= 2660 2661
ind 65
* 17 1528
= 2664 1
= 62 1
+ 52 0
+ 62 0
= 2668 329
= 1 315
refl 409
law 2671
subst 2670 409 0 425 2672
refl 2667
law 2674
subst 2669 0 409 2673 2675
= 1 2668
add0 52
law 2678
subst 2677 2667 52 2679 2675
subst 2666 2667 2661 2676 2680
= 2664 63
refl 2660
law 2683
subst 2682 422 1 1532 2684
subst 2665 52 2661 2681 2685
mp 2662 2663 2686
* 94 1773
= 2688 1
* 17 9
s 18
* 94 2691
= 2692 1
+ 61 17
* 94 18
+ 2695 94
= 2696 1
+ 64 17
+ 273 130
+ 2699 94
= 2700 1
+ 63 17
+ 62 2702
+ 130 94
+ 273 2704
= 2705 274
* 94 6
= 1 2707
mulS 17 1
law 2709
refl 2655
law 2711
subst 2708 2655 2702 2710 2712
refl 2703
law 2714
subst 2706 2702 2655 2713 2715
+ 2699 1
+ 273 287
= 2717 2718
+ 504 1
+ 233 8
= 2720 2721
all 2722
spec 23 62 399
spec 2723 63 2724
spec 2719 17 2725
subst 2701 2703 2656 2716 2726
= 2696 1488
refl 2694
law 2729
subst 2728 61 64 399 2730
subst 2697 2698 2656 2727 2731
mulS 17 8
law 2733
subst 2693 2694 2656 2732 2734
= 2688 2128
addS 5 1
law 2737
refl 2654
law 2739
subst 2736 1759 9 2738 2740
subst 2689 2690 2656 2735 2741
intro 2742
gen 2743
mp 2659 2687 2744
gen 2745
gen 2746
mp 68 2653 2747
intro 2748
* 5 166
* 166 5
= 2750 2751
imp 58 2752
all 2753
* 1 0
= 2755 48
ind 58
= 409 1
* 0 5
= 1 2759
spec 49 1 399
refl 48
law 2762
subst 2760 48 0 2761 2763
mul0 1
law 2765
subst 2758 0 48 2764 2766
mp 2756 2757 2767
* 17 6
= 2769 1
+ 52 5
+ 62 17
= 2772 1
+ 57 5
* 6 17
= 1 2775
spec 55 1 399
spec 54 5 2777
refl 2751
law 2779
subst 2776 2751 2774 2778 2780
= 2772 42
refl 2771
law 2783
subst 2782 52 57 399 2784
subst 2773 2774 2751 2781 2785
mulS 5 1
law 2787
subst 2770 2771 2751 2786 2788
intro 2789
gen 2790
mp 2754 2768 2791
gen 2792
mp 60 2749 2793
intro 2794
* 6 166
+ 2750 166
= 2796 2797
imp 54 2798
all 2799
* 166 0
+ 2755 0
= 2801 2802
ind 54
* 6 0
= 2805 1
= 1 410
add0 2755
law 2808
refl 2802
law 2810
subst 2807 2802 2755 2809 2811
= 1 409
refl 2755
law 2814
subst 2813 2755 0 2766 2815
subst 455 2755 2802 2812 2816
mul0 166
law 2818
subst 2806 0 2802 2817 2819
mp 2803 2804 2820
* 141 6
= 2822 1
+ 51 6
+ 837 141
= 2825 1
+ 53 6
+ 62 5
+ 2828 141
= 2829 1
+ 53 5
s 2831
+ 2828 17
s 2833
= 2834 1
+ 2771 1
s 2836
+ 2772 5
s 2838
= 2839 1
+ 2771 166
+ 2772 6
= 2842 1761
= 1 2769
refl 2750
law 2845
subst 2844 2750 2771 2788 2846
refl 2841
law 2848
subst 2843 2771 2750 2847 2849
= 1 2842
addS 2771 1
law 2852
subst 2851 2841 2837 2853 2849
subst 2840 2841 2797 2850 2854
= 2834 166
+ 2828 1
+ 329 5
= 2857 2858
+ 273 5
+ 2860 1
+ 274 5
= 2861 2862
all 2863
spec 29 52 399
spec 2864 1 2865
spec 2859 5 2866
refl 2832
law 2868
subst 2856 2831 2836 2867 2869
subst 2835 2837 2797 2855 2870
addS 53 5
law 2872
subst 2830 2832 2797 2871 2873
= 2825 1765
refl 2824
law 2876
subst 2875 51 53 399 2877
subst 2826 2827 2797 2874 2878
mulS 6 1
law 2880
subst 2823 2824 2797 2879 2881
intro 2882
gen 2883
mp 2800 2821 2884
gen 2885
mp 56 2795 2886
intro 2887
* 0 166
= 2889 0
imp 49 2890
all 2891
* 0 0
= 2893 0
ind 49
mul0 0
law 2896
mp 2894 2895 2897
* 0 6
= 2899 1
+ 48 0
+ 2759 0
= 2902 1
add0 48
law 2904
subst 2903 48 0 399 2905
mulS 0 1
law 2907
subst 2900 2901 0 2906 2908
intro 2909
gen 2910
mp 2892 2898 2911
mp 50 2888 2912
intro 2913
= 95 25
imp 2915 498
= 110 8
= 109 5
imp 2917 2918
all 2919
spec 40 17 399
spec 2920 5 2921
spec 2916 1 2922
= 117 1
= 1873 1
spec 14 5 1522
subst 2925 13 8 2926 399
subst 2924 42 8 2927 1916
mp 36 2923 2928
intro 2929
gen 2930
gen 2931
gen 2932
mp 47 2914 2933
intro 2934
+ 17 166
= 2936 1759
imp 2937 37
imp 38 2938
all 2939
= 1528 422
imp 2941 86
ind 38
subst 2589 422 1 1532 399
subst 250 1528 1 2944 1782
intro 2945
mp 2942 2943 2946
= 1868 9
inj 25 8
law 2949
+ 94 6
= 2951 1
subst 2952 1759 9 2738 399
= 1 2951
addS 17 1
law 2955
refl 2936
law 2957
subst 2954 2936 1868 2956 2958
subst 1871 2936 9 2953 2959
mp 2948 2950 2960
mp 36 399 2961
intro 2962
intro 2963
gen 2964
mp 2940 2947 2965
gen 2966
gen 2967
mp 41 2935 2968
intro 2969
+ 94 18
= 2971 1
+ 2612 5
= 2973 1
+ 2401 1
+ 17 94
+ 2976 1
+ 17 95
= 2977 2978
spec 2379 17 2380
spec 2979 1 2980
= 2973 13
spec 1884 5 1885
refl 19
law 2984
subst 2982 18 2401 2983 2985
subst 2974 2975 31 2981 2986
= 1 2973
+ 2612 1
+ 94 25
= 2989 2990
= 2513 2422
all 2992
spec 23 17 399
spec 2993 5 2994
spec 2991 1 2995
subst 2988 19 20 2996 2985
subst 2972 19 31 2987 2997
gen 2998
gen 2999
gen 3000
mp 35 2970 3001
intro 3002
+ 17 13
+ 117 17
= 1 3005
spec 2993 1 2994
spec 2378 5 3007
refl 26
law 3009
subst 3006 26 3004 3008 3010
= 2971 95
refl 20
law 3013
subst 3012 8 13 1793 3014
subst 2972 3004 26 3011 3015
subst 2974 20 26 3016 2996
gen 3017
gen 3018
gen 3019
mp 30 3003 3020
intro 3021
+ 18 166
+ 17 1759
= 3023 3024
imp 21 3025
all 3026
+ 8 0
+ 5 422
= 3028 3029
ind 21
+ 18 0
= 3032 1
= 18 25
= 1 1528
refl 422
law 3036
subst 3035 422 1 1532 3037
refl 8
law 3039
subst 3034 1 422 3038 3040
add0 8
law 3042
subst 3033 8 3029 3041 3043
mp 3030 3031 3044
+ 2612 6
= 3046 1
s 19
s 2973
= 3049 1
s 20
s 2971
= 3052 1
+ 17 9
+ 94 2691
= 3055 95
= 1 1773
subst 3057 1759 9 2738 1841
refl 3054
law 3059
subst 3056 9 1759 3058 3060
= 1 3055
addS 17 8
law 3063
subst 3062 3054 3051 3064 3060
subst 3053 3054 3024 3061 3065
= 3049 166
refl 3048
law 3068
subst 3067 19 20 399 3069
subst 3050 3051 3024 3066 3070
addS 18 1
law 3072
subst 3047 3048 3024 3071 3073
intro 3074
gen 3075
mp 3027 3045 3076
gen 3077
gen 3078
mp 24 3022 3079
intro 3080
+ 166 5
= 1759 3082
imp 14 3083
all 3084
= 422 2
ind 14
+ 0 5
= 1 3088
refl 2
law 3090
subst 3089 2 1 2599 3091
subst 2587 1 2 3092 1532
mp 3086 3087 3093
= 2691 1
s 13
+ 6 17
= 1 3097
spec 11 1 399
spec 10 5 3099
refl 3082
law 3101
subst 3098 3082 3096 3100 3102
= 2691 166
refl 9
law 3105
subst 3104 8 13 399 3106
subst 3095 3096 3082 3103 3107
subst 1774 9 3082 3108 2738
intro 3109
gen 3110
mp 3085 3094 3111
gen 3112
mp 16 3081 3113
intro 3114
+ 6 166
s 1759
= 3116 3117
imp 10 3118
all 3119
+ 166 0
= 3121 1527
ind 10
+ 6 0
= 3124 1
subst 1713 1 422 3038 1735
add0 166
law 3127
subst 3125 166 1527 3126 3128
mp 3122 3123 3129
+ 141 6
= 3131 1
s 7
s 1775
= 3134 1
s 9
s 2691
= 3137 166
refl 3136
law 3139
subst 3138 9 1759 3058 3140
= 3134 166
refl 3133
law 3143
subst 3142 7 9 399 3144
subst 3135 3136 3117 3141 3145
addS 6 1
law 3147
subst 3132 3133 3117 3146 3148
intro 3149
gen 3150
mp 3120 3130 3151
gen 3152
mp 12 3115 3153
intro 3154
+ 0 166
= 3156 166
imp 3 3157
all 3158
= 419 0
ind 3
mp 3160 3161 421
+ 0 6
= 3163 1
s 2
s 3088
= 3166 166
refl 3165
law 3168
subst 3167 2 1 399 3169
addS 0 1
law 3171
subst 3164 3165 166 3170 3172
intro 3173
gen 3174
mp 3159 3162 3175
mp 4 3155 3176"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((((n0 * n1) + n2) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (((n0 * n1) + n2) = 0))))) → (n1 = 0)))) :=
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
