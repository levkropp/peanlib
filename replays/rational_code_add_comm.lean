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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n5
v n0
s 1
* 0 2
v n2
v n3
s 5
* 4 6
+ 3 7
* 2 6
* 8 9
v n1
* 11 6
v n4
* 13 2
+ 12 14
* 6 2
* 15 16
+ 10 17
+ 14 12
* 19 9
+ 7 3
* 21 16
+ 20 22
= 18 23
all 24
all 25
all 26
all 27
all 28
all 29"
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
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n6
* 76 6
v n3
v n4
s 79
* 78 80
+ 77 81
* 6 80
* 82 83
* 17 80
v n5
* 86 6
+ 85 87
* 80 6
* 88 89
+ 84 90
= 91 1
* 78 79
* 1 93
* 1 94
* 78 86
* 1 96
* 1 97
* 1 79
* 1 99
* 1 86
* 1 101
* 5 78
* 1 103
* 78 78
* 5 105
* 1 106
* 1 17
* 17 78
* 1 109
* 17 105
* 1 111
+ 79 86
+ 96 113
+ 93 114
+ 111 115
+ 109 116
+ 109 117
+ 17 118
+ 106 119
+ 103 120
+ 103 121
+ 5 122
+ 101 123
+ 101 124
+ 99 125
+ 99 126
+ 97 127
+ 97 128
+ 94 129
+ 94 130
+ 112 131
+ 110 132
+ 110 133
+ 108 134
+ 107 135
+ 104 136
+ 104 137
+ 52 138
+ 102 139
+ 100 140
+ 98 141
+ 95 142
s 1
* 79 144
s 78
* 5 146
+ 145 147
* 144 146
* 148 149
* 17 146
* 86 144
+ 151 152
* 146 144
* 153 154
+ 150 155
+ 87 85
* 157 83
+ 81 77
* 159 89
+ 158 160
= 1 161
= 161 1
+ 93 79
+ 106 164
+ 103 165
+ 103 166
+ 5 167
+ 99 168
+ 99 169
+ 94 170
+ 94 171
+ 107 172
+ 104 173
+ 104 174
+ 52 175
+ 100 176
+ 95 177
+ 96 86
+ 111 179
+ 109 180
+ 109 181
+ 17 182
+ 101 183
+ 101 184
+ 97 185
+ 97 186
+ 112 187
+ 110 188
+ 110 189
+ 108 190
+ 102 191
+ 98 192
+ 178 193
* 79 86
* 5 195
* 5 196
* 5 86
* 5 198
* 5 17
* 17 79
* 5 201
* 79 79
* 17 203
* 5 204
+ 195 86
+ 204 206
+ 201 207
+ 201 208
+ 17 209
+ 198 210
+ 198 211
+ 196 212
+ 196 213
+ 205 214
+ 202 215
+ 202 216
+ 200 217
+ 199 218
+ 197 219
* 79 76
* 5 221
* 5 222
* 5 76
* 5 224
* 5 93
* 78 203
* 5 227
+ 221 76
+ 227 229
+ 93 230
+ 93 231
+ 78 232
+ 224 233
+ 224 234
+ 222 235
+ 222 236
+ 228 237
+ 226 238
+ 226 239
+ 103 240
+ 225 241
+ 223 242
+ 220 243
= 244 1
+ 177 193
+ 95 246
+ 219 243
+ 197 248
+ 197 1
= 249 250
= 248 1
+ 98 140
+ 100 253
+ 223 1
+ 199 255
+ 199 1
+ 223 257
= 256 258
* 17 76
* 17 260
+ 261 8
+ 261 1
+ 5 263
= 262 264
all 265
hyp
spec 34 100 267
spec 266 98 268
spec 259 140 269
+ 176 193
+ 100 271
+ 218 243
+ 199 273
= 274 257
= 273 1
+ 102 138
+ 98 277
+ 52 278
+ 86 76
+ 221 280
+ 195 281
+ 227 282
+ 93 283
+ 93 284
+ 78 285
+ 204 286
+ 201 287
+ 201 288
+ 17 289
+ 224 290
+ 224 291
+ 198 292
+ 198 293
+ 222 294
+ 222 295
+ 196 296
+ 196 297
+ 228 298
+ 226 299
+ 226 300
+ 103 301
+ 205 302
+ 202 303
+ 202 304
+ 225 305
+ 223 306
+ 200 307
= 308 1
+ 52 277
+ 98 310
+ 200 306
+ 223 312
= 313 255
+ 225 1
+ 200 315
+ 200 1
+ 225 317
= 316 318
+ 109 8
+ 109 1
+ 5 321
= 320 322
all 323
spec 34 52 267
spec 324 102 325
spec 319 138 326
refl 311
law 328
subst 314 310 140 327 329
+ 200 255
+ 223 317
= 331 332
spec 324 98 325
spec 333 277 334
subst 309 311 253 330 335
+ 175 193
+ 52 337
+ 217 243
+ 200 339
= 340 317
= 339 1
+ 102 137
+ 98 343
+ 104 344
+ 225 304
+ 223 346
+ 202 347
= 348 1
+ 104 343
+ 98 350
+ 202 346
+ 223 352
= 353 255
+ 202 315
+ 202 1
+ 225 356
= 355 357
* 17 96
+ 359 8
+ 359 1
+ 5 361
= 360 362
all 363
spec 34 104 267
spec 364 102 365
spec 358 137 366
refl 351
law 368
subst 354 350 277 367 369
+ 202 255
+ 223 356
= 371 372
spec 364 98 365
spec 373 343 374
subst 349 351 278 370 375
+ 174 193
+ 104 377
+ 216 243
+ 202 379
= 380 356
= 379 1
+ 102 136
+ 98 383
+ 104 384
+ 225 303
+ 223 386
+ 202 387
= 388 1
+ 104 383
+ 98 390
+ 202 386
+ 223 392
= 393 255
spec 358 136 366
refl 391
law 396
subst 394 390 343 395 397
spec 373 383 374
subst 389 391 344 398 399
+ 173 193
+ 104 401
+ 215 243
+ 202 403
= 404 356
= 403 1
+ 102 135
+ 98 407
+ 107 408
+ 225 302
+ 223 410
+ 205 411
= 412 1
+ 107 407
+ 98 414
+ 205 410
+ 223 416
= 417 255
+ 205 315
+ 205 1
+ 225 420
= 419 421
* 86 86
* 78 423
* 17 424
+ 425 8
+ 425 1
+ 5 427
= 426 428
all 429
spec 34 107 267
spec 430 102 431
spec 422 135 432
refl 415
law 434
subst 418 414 383 433 435
+ 205 255
+ 223 420
= 437 438
spec 430 98 431
spec 439 407 440
subst 413 415 384 436 441
+ 172 193
+ 107 443
+ 214 243
+ 205 445
= 446 420
= 445 1
+ 112 130
+ 110 449
+ 110 450
+ 108 451
+ 102 452
+ 98 453
+ 94 454
+ 228 297
+ 226 456
+ 226 457
+ 103 458
+ 225 459
+ 223 460
+ 196 461
= 462 1
+ 94 453
+ 98 464
+ 196 460
+ 223 466
= 467 255
= 466 1
+ 94 452
+ 102 470
+ 196 459
+ 225 472
= 473 315
= 472 1
+ 94 451
+ 108 476
+ 196 458
+ 103 478
+ 103 1
= 479 480
= 478 1
+ 94 450
+ 110 483
+ 196 457
+ 226 485
+ 226 1
= 486 487
= 485 1
+ 94 449
+ 110 490
+ 196 456
+ 226 492
= 493 487
+ 228 1
+ 196 495
+ 196 1
+ 228 497
= 496 498
* 86 76
* 17 500
+ 501 8
+ 501 1
+ 5 503
= 502 504
all 505
spec 34 94 267
spec 506 112 507
spec 499 130 508
refl 491
law 510
subst 494 490 132 509 511
+ 196 487
+ 226 497
= 513 514
spec 506 110 507
spec 515 449 516
subst 489 491 133 512 517
refl 484
law 519
subst 488 483 133 518 520
spec 515 450 516
subst 482 484 134 521 522
refl 477
law 524
subst 481 476 134 523 525
+ 196 480
+ 103 497
= 527 528
spec 506 108 507
spec 529 451 530
subst 475 477 135 526 531
refl 471
law 533
subst 474 470 135 532 534
+ 196 315
+ 225 497
= 536 537
spec 506 102 507
spec 538 452 539
subst 469 471 407 535 540
refl 465
law 542
subst 468 464 407 541 543
+ 196 255
+ 223 497
= 545 546
spec 506 98 507
spec 547 453 548
subst 463 465 408 544 549
+ 171 193
+ 94 551
+ 213 243
+ 196 553
= 554 497
= 553 1
+ 112 129
+ 110 557
+ 110 558
+ 108 559
+ 102 560
+ 98 561
+ 94 562
+ 228 296
+ 226 564
+ 226 565
+ 103 566
+ 225 567
+ 223 568
+ 196 569
= 570 1
+ 94 561
+ 98 572
+ 196 568
+ 223 574
= 575 255
= 574 1
+ 94 560
+ 102 578
+ 196 567
+ 225 580
= 581 315
= 580 1
+ 94 559
+ 108 584
+ 196 566
+ 103 586
= 587 480
= 586 1
+ 94 558
+ 110 590
+ 196 565
+ 226 592
= 593 487
= 592 1
+ 94 557
+ 110 596
+ 196 564
+ 226 598
= 599 487
spec 499 129 508
refl 597
law 602
subst 600 596 449 601 603
spec 515 557 516
subst 595 597 450 604 605
refl 591
law 607
subst 594 590 450 606 608
spec 515 558 516
subst 589 591 451 609 610
refl 585
law 612
subst 588 584 451 611 613
spec 529 559 530
subst 583 585 452 614 615
refl 579
law 617
subst 582 578 452 616 618
spec 538 560 539
subst 577 579 453 619 620
refl 573
law 622
subst 576 572 453 621 623
spec 547 561 548
subst 571 573 454 624 625
+ 170 193
+ 94 627
+ 212 243
+ 196 629
= 630 497
= 629 1
+ 97 126
+ 97 633
+ 112 634
+ 110 635
+ 110 636
+ 108 637
+ 102 638
+ 98 639
+ 99 640
+ 222 293
+ 222 642
+ 228 643
+ 226 644
+ 226 645
+ 103 646
+ 225 647
+ 223 648
+ 198 649
= 650 1
+ 99 639
+ 98 652
+ 198 648
+ 223 654
= 655 255
= 654 1
+ 99 638
+ 102 658
+ 198 647
+ 225 660
= 661 315
= 660 1
+ 99 637
+ 108 664
+ 198 646
+ 103 666
= 667 480
= 666 1
+ 99 636
+ 110 670
+ 198 645
+ 226 672
= 673 487
= 672 1
+ 99 635
+ 110 676
+ 198 644
+ 226 678
= 679 487
= 678 1
+ 99 634
+ 112 682
+ 198 643
+ 228 684
= 685 495
= 684 1
+ 99 633
+ 97 688
+ 198 642
+ 222 690
+ 222 1
= 691 692
+ 198 692
+ 198 1
+ 222 695
= 694 696
+ 260 8
+ 260 1
+ 5 699
= 698 700
all 701
spec 34 99 267
spec 702 97 703
spec 697 126 704
refl 689
law 706
subst 693 688 128 705 707
spec 697 633 704
subst 687 689 129 708 709
refl 683
law 711
subst 686 682 129 710 712
+ 198 495
+ 228 695
= 714 715
spec 702 112 703
spec 716 634 717
subst 681 683 557 713 718
refl 677
law 720
subst 680 676 557 719 721
+ 198 487
+ 226 695
= 723 724
spec 702 110 703
spec 725 635 726
subst 675 677 558 722 727
refl 671
law 729
subst 674 670 558 728 730
spec 725 636 726
subst 669 671 559 731 732
refl 665
law 734
subst 668 664 559 733 735
+ 198 480
+ 103 695
= 737 738
spec 702 108 703
spec 739 637 740
subst 663 665 560 736 741
refl 659
law 743
subst 662 658 560 742 744
+ 198 315
+ 225 695
= 746 747
spec 702 102 703
spec 748 638 749
subst 657 659 561 745 750
refl 653
law 752
subst 656 652 561 751 753
+ 198 255
+ 223 695
= 755 756
spec 702 98 703
spec 757 639 758
subst 651 653 562 754 759
+ 169 193
+ 99 761
+ 211 243
+ 198 763
= 764 695
= 763 1
+ 97 125
+ 97 767
+ 112 768
+ 110 769
+ 110 770
+ 108 771
+ 102 772
+ 98 773
+ 99 774
+ 222 292
+ 222 776
+ 228 777
+ 226 778
+ 226 779
+ 103 780
+ 225 781
+ 223 782
+ 198 783
= 784 1
+ 99 773
+ 98 786
+ 198 782
+ 223 788
= 789 255
= 788 1
+ 99 772
+ 102 792
+ 198 781
+ 225 794
= 795 315
= 794 1
+ 99 771
+ 108 798
+ 198 780
+ 103 800
= 801 480
= 800 1
+ 99 770
+ 110 804
+ 198 779
+ 226 806
= 807 487
= 806 1
+ 99 769
+ 110 810
+ 198 778
+ 226 812
= 813 487
= 812 1
+ 99 768
+ 112 816
+ 198 777
+ 228 818
= 819 495
= 818 1
+ 99 767
+ 97 822
+ 198 776
+ 222 824
= 825 692
spec 697 125 704
refl 823
law 828
subst 826 822 633 827 829
spec 697 767 704
subst 821 823 634 830 831
refl 817
law 833
subst 820 816 634 832 834
spec 716 768 717
subst 815 817 635 835 836
refl 811
law 838
subst 814 810 635 837 839
spec 725 769 726
subst 809 811 636 840 841
refl 805
law 843
subst 808 804 636 842 844
spec 725 770 726
subst 803 805 637 845 846
refl 799
law 848
subst 802 798 637 847 849
spec 739 771 740
subst 797 799 638 850 851
refl 793
law 853
subst 796 792 638 852 854
spec 748 772 749
subst 791 793 639 855 856
refl 787
law 858
subst 790 786 639 857 859
spec 757 773 758
subst 785 787 640 860 861
+ 168 193
+ 99 863
+ 210 243
+ 198 865
= 866 695
= 865 1
+ 101 122
+ 101 869
+ 97 870
+ 97 871
+ 112 872
+ 110 873
+ 110 874
+ 108 875
+ 102 876
+ 98 877
+ 5 878
+ 224 289
+ 224 880
+ 222 881
+ 222 882
+ 228 883
+ 226 884
+ 226 885
+ 103 886
+ 225 887
+ 223 888
+ 17 889
= 890 1
+ 5 877
+ 98 892
+ 17 888
+ 223 894
= 895 255
= 894 1
+ 5 876
+ 102 898
+ 17 887
+ 225 900
= 901 315
= 900 1
+ 5 875
+ 108 904
+ 17 886
+ 103 906
= 907 480
= 906 1
+ 5 874
+ 110 910
+ 17 885
+ 226 912
= 913 487
= 912 1
+ 5 873
+ 110 916
+ 17 884
+ 226 918
= 919 487
= 918 1
+ 5 872
+ 112 922
+ 17 883
+ 228 924
= 925 495
= 924 1
+ 5 871
+ 97 928
+ 17 882
+ 222 930
= 931 692
= 930 1
+ 5 870
+ 97 934
+ 17 881
+ 222 936
= 937 692
= 936 1
+ 5 869
+ 101 940
+ 17 880
+ 224 942
+ 224 1
= 943 944
+ 17 944
+ 224 25
= 946 947
+ 78 8
+ 78 1
+ 5 950
= 949 951
all 952
spec 34 5 267
spec 953 101 954
spec 948 122 955
refl 941
law 957
subst 945 940 124 956 958
spec 948 869 955
subst 939 941 125 959 960
refl 935
law 962
subst 938 934 125 961 963
+ 17 692
+ 222 25
= 965 966
spec 953 97 954
spec 967 870 968
subst 933 935 767 964 969
refl 929
law 971
subst 932 928 767 970 972
spec 967 871 968
subst 927 929 768 973 974
refl 923
law 976
subst 926 922 768 975 977
+ 17 495
+ 228 25
= 979 980
spec 953 112 954
spec 981 872 982
subst 921 923 769 978 983
refl 917
law 985
subst 920 916 769 984 986
+ 17 487
+ 226 25
= 988 989
spec 953 110 954
spec 990 873 991
subst 915 917 770 987 992
refl 911
law 994
subst 914 910 770 993 995
spec 990 874 991
subst 909 911 771 996 997
refl 905
law 999
subst 908 904 771 998 1000
+ 17 480
+ 103 25
= 1002 1003
spec 953 108 954
spec 1004 875 1005
subst 903 905 772 1001 1006
refl 899
law 1008
subst 902 898 772 1007 1009
+ 17 315
+ 225 25
= 1011 1012
spec 953 102 954
spec 1013 876 1014
subst 897 899 773 1010 1015
refl 893
law 1017
subst 896 892 773 1016 1018
+ 17 255
+ 223 25
= 1020 1021
spec 953 98 954
spec 1022 877 1023
subst 891 893 774 1019 1024
+ 167 193
+ 5 1026
+ 209 243
+ 17 1028
= 1029 25
= 1028 1
+ 101 121
+ 101 1032
+ 97 1033
+ 97 1034
+ 112 1035
+ 110 1036
+ 110 1037
+ 108 1038
+ 102 1039
+ 98 1040
+ 103 1041
+ 224 288
+ 224 1043
+ 222 1044
+ 222 1045
+ 228 1046
+ 226 1047
+ 226 1048
+ 103 1049
+ 225 1050
+ 223 1051
+ 201 1052
= 1053 1
+ 103 1040
+ 98 1055
+ 201 1051
+ 223 1057
= 1058 255
= 1057 1
+ 103 1039
+ 102 1061
+ 201 1050
+ 225 1063
= 1064 315
= 1063 1
+ 103 1038
+ 108 1067
+ 201 1049
+ 103 1069
= 1070 480
= 1069 1
+ 103 1037
+ 110 1073
+ 201 1048
+ 226 1075
= 1076 487
= 1075 1
+ 103 1036
+ 110 1079
+ 201 1047
+ 226 1081
= 1082 487
= 1081 1
+ 103 1035
+ 112 1085
+ 201 1046
+ 228 1087
= 1088 495
= 1087 1
+ 103 1034
+ 97 1091
+ 201 1045
+ 222 1093
= 1094 692
= 1093 1
+ 103 1033
+ 97 1097
+ 201 1044
+ 222 1099
= 1100 692
= 1099 1
+ 103 1032
+ 101 1103
+ 201 1043
+ 224 1105
= 1106 944
+ 201 944
+ 201 1
+ 224 1109
= 1108 1110
+ 96 8
+ 96 1
+ 5 1113
= 1112 1114
all 1115
spec 34 103 267
spec 1116 101 1117
spec 1111 121 1118
refl 1104
law 1120
subst 1107 1103 869 1119 1121
spec 1111 1032 1118
subst 1102 1104 870 1122 1123
refl 1098
law 1125
subst 1101 1097 870 1124 1126
+ 201 692
+ 222 1109
= 1128 1129
spec 1116 97 1117
spec 1130 1033 1131
subst 1096 1098 871 1127 1132
refl 1092
law 1134
subst 1095 1091 871 1133 1135
spec 1130 1034 1131
subst 1090 1092 872 1136 1137
refl 1086
law 1139
subst 1089 1085 872 1138 1140
+ 201 495
+ 228 1109
= 1142 1143
spec 1116 112 1117
spec 1144 1035 1145
subst 1084 1086 873 1141 1146
refl 1080
law 1148
subst 1083 1079 873 1147 1149
+ 201 487
+ 226 1109
= 1151 1152
spec 1116 110 1117
spec 1153 1036 1154
subst 1078 1080 874 1150 1155
refl 1074
law 1157
subst 1077 1073 874 1156 1158
spec 1153 1037 1154
subst 1072 1074 875 1159 1160
refl 1068
law 1162
subst 1071 1067 875 1161 1163
+ 201 480
+ 103 1109
= 1165 1166
spec 1116 108 1117
spec 1167 1038 1168
subst 1066 1068 876 1164 1169
refl 1062
law 1171
subst 1065 1061 876 1170 1172
+ 201 315
+ 225 1109
= 1174 1175
spec 1116 102 1117
spec 1176 1039 1177
subst 1060 1062 877 1173 1178
refl 1056
law 1180
subst 1059 1055 877 1179 1181
+ 201 255
+ 223 1109
= 1183 1184
spec 1116 98 1117
spec 1185 1040 1186
subst 1054 1056 878 1182 1187
+ 166 193
+ 103 1189
+ 208 243
+ 201 1191
= 1192 1109
= 1191 1
+ 101 120
+ 101 1195
+ 97 1196
+ 97 1197
+ 112 1198
+ 110 1199
+ 110 1200
+ 108 1201
+ 102 1202
+ 98 1203
+ 103 1204
+ 224 287
+ 224 1206
+ 222 1207
+ 222 1208
+ 228 1209
+ 226 1210
+ 226 1211
+ 103 1212
+ 225 1213
+ 223 1214
+ 201 1215
= 1216 1
+ 103 1203
+ 98 1218
+ 201 1214
+ 223 1220
= 1221 255
= 1220 1
+ 103 1202
+ 102 1224
+ 201 1213
+ 225 1226
= 1227 315
= 1226 1
+ 103 1201
+ 108 1230
+ 201 1212
+ 103 1232
= 1233 480
= 1232 1
+ 103 1200
+ 110 1236
+ 201 1211
+ 226 1238
= 1239 487
= 1238 1
+ 103 1199
+ 110 1242
+ 201 1210
+ 226 1244
= 1245 487
= 1244 1
+ 103 1198
+ 112 1248
+ 201 1209
+ 228 1250
= 1251 495
= 1250 1
+ 103 1197
+ 97 1254
+ 201 1208
+ 222 1256
= 1257 692
= 1256 1
+ 103 1196
+ 97 1260
+ 201 1207
+ 222 1262
= 1263 692
= 1262 1
+ 103 1195
+ 101 1266
+ 201 1206
+ 224 1268
= 1269 944
spec 1111 120 1118
refl 1267
law 1272
subst 1270 1266 1032 1271 1273
spec 1111 1195 1118
subst 1265 1267 1033 1274 1275
refl 1261
law 1277
subst 1264 1260 1033 1276 1278
spec 1130 1196 1131
subst 1259 1261 1034 1279 1280
refl 1255
law 1282
subst 1258 1254 1034 1281 1283
spec 1130 1197 1131
subst 1253 1255 1035 1284 1285
refl 1249
law 1287
subst 1252 1248 1035 1286 1288
spec 1144 1198 1145
subst 1247 1249 1036 1289 1290
refl 1243
law 1292
subst 1246 1242 1036 1291 1293
spec 1153 1199 1154
subst 1241 1243 1037 1294 1295
refl 1237
law 1297
subst 1240 1236 1037 1296 1298
spec 1153 1200 1154
subst 1235 1237 1038 1299 1300
refl 1231
law 1302
subst 1234 1230 1038 1301 1303
spec 1167 1201 1168
subst 1229 1231 1039 1304 1305
refl 1225
law 1307
subst 1228 1224 1039 1306 1308
spec 1176 1202 1177
subst 1223 1225 1040 1309 1310
refl 1219
law 1312
subst 1222 1218 1040 1311 1313
spec 1185 1203 1186
subst 1217 1219 1041 1314 1315
+ 165 193
+ 103 1317
+ 207 243
+ 201 1319
= 1320 1109
= 1319 1
+ 101 119
+ 101 1323
+ 97 1324
+ 97 1325
+ 112 1326
+ 110 1327
+ 110 1328
+ 108 1329
+ 102 1330
+ 98 1331
+ 106 1332
+ 224 286
+ 224 1334
+ 222 1335
+ 222 1336
+ 228 1337
+ 226 1338
+ 226 1339
+ 103 1340
+ 225 1341
+ 223 1342
+ 204 1343
= 1344 1
+ 106 1331
+ 98 1346
+ 204 1342
+ 223 1348
= 1349 255
= 1348 1
+ 106 1330
+ 102 1352
+ 204 1341
+ 225 1354
= 1355 315
= 1354 1
+ 106 1329
+ 108 1358
+ 204 1340
+ 103 1360
= 1361 480
= 1360 1
+ 106 1328
+ 110 1364
+ 204 1339
+ 226 1366
= 1367 487
= 1366 1
+ 106 1327
+ 110 1370
+ 204 1338
+ 226 1372
= 1373 487
= 1372 1
+ 106 1326
+ 112 1376
+ 204 1337
+ 228 1378
= 1379 495
= 1378 1
+ 106 1325
+ 97 1382
+ 204 1336
+ 222 1384
= 1385 692
= 1384 1
+ 106 1324
+ 97 1388
+ 204 1335
+ 222 1390
= 1391 692
= 1390 1
+ 106 1323
+ 101 1394
+ 204 1334
+ 224 1396
= 1397 944
+ 204 944
+ 204 1
+ 224 1400
= 1399 1401
+ 424 8
+ 424 1
+ 5 1404
= 1403 1405
all 1406
spec 34 106 267
spec 1407 101 1408
spec 1402 119 1409
refl 1395
law 1411
subst 1398 1394 1195 1410 1412
spec 1402 1323 1409
subst 1393 1395 1196 1413 1414
refl 1389
law 1416
subst 1392 1388 1196 1415 1417
+ 204 692
+ 222 1400
= 1419 1420
spec 1407 97 1408
spec 1421 1324 1422
subst 1387 1389 1197 1418 1423
refl 1383
law 1425
subst 1386 1382 1197 1424 1426
spec 1421 1325 1422
subst 1381 1383 1198 1427 1428
refl 1377
law 1430
subst 1380 1376 1198 1429 1431
+ 204 495
+ 228 1400
= 1433 1434
spec 1407 112 1408
spec 1435 1326 1436
subst 1375 1377 1199 1432 1437
refl 1371
law 1439
subst 1374 1370 1199 1438 1440
+ 204 487
+ 226 1400
= 1442 1443
spec 1407 110 1408
spec 1444 1327 1445
subst 1369 1371 1200 1441 1446
refl 1365
law 1448
subst 1368 1364 1200 1447 1449
spec 1444 1328 1445
subst 1363 1365 1201 1450 1451
refl 1359
law 1453
subst 1362 1358 1201 1452 1454
+ 204 480
+ 103 1400
= 1456 1457
spec 1407 108 1408
spec 1458 1329 1459
subst 1357 1359 1202 1455 1460
refl 1353
law 1462
subst 1356 1352 1202 1461 1463
+ 204 315
+ 225 1400
= 1465 1466
spec 1407 102 1408
spec 1467 1330 1468
subst 1351 1353 1203 1464 1469
refl 1347
law 1471
subst 1350 1346 1203 1470 1472
+ 204 255
+ 223 1400
= 1474 1475
spec 1407 98 1408
spec 1476 1331 1477
subst 1345 1347 1204 1473 1478
+ 164 193
+ 106 1480
+ 206 243
+ 204 1482
= 1483 1400
= 1482 1
+ 111 114
+ 109 1486
+ 109 1487
+ 17 1488
+ 101 1489
+ 101 1490
+ 97 1491
+ 97 1492
+ 112 1493
+ 110 1494
+ 110 1495
+ 108 1496
+ 102 1497
+ 98 1498
+ 93 1499
+ 227 281
+ 93 1501
+ 93 1502
+ 78 1503
+ 224 1504
+ 224 1505
+ 222 1506
+ 222 1507
+ 228 1508
+ 226 1509
+ 226 1510
+ 103 1511
+ 225 1512
+ 223 1513
+ 195 1514
= 1515 1
+ 93 1498
+ 98 1517
+ 195 1513
+ 223 1519
= 1520 255
= 1519 1
+ 93 1497
+ 102 1523
+ 195 1512
+ 225 1525
= 1526 315
= 1525 1
+ 93 1496
+ 108 1529
+ 195 1511
+ 103 1531
= 1532 480
= 1531 1
+ 93 1495
+ 110 1535
+ 195 1510
+ 226 1537
= 1538 487
= 1537 1
+ 93 1494
+ 110 1541
+ 195 1509
+ 226 1543
= 1544 487
= 1543 1
+ 93 1493
+ 112 1547
+ 195 1508
+ 228 1549
= 1550 495
= 1549 1
+ 93 1492
+ 97 1553
+ 195 1507
+ 222 1555
= 1556 692
= 1555 1
+ 93 1491
+ 97 1559
+ 195 1506
+ 222 1561
= 1562 692
= 1561 1
+ 93 1490
+ 101 1565
+ 195 1505
+ 224 1567
= 1568 944
= 1567 1
+ 93 1489
+ 101 1571
+ 195 1504
+ 224 1573
= 1574 944
= 1573 1
+ 93 1488
+ 17 1577
+ 195 1503
+ 78 1579
= 1580 950
= 1579 1
+ 93 1487
+ 109 1583
+ 195 1502
+ 93 1585
+ 93 1
= 1586 1587
= 1585 1
+ 93 1486
+ 109 1590
+ 195 1501
+ 93 1592
= 1593 1587
+ 227 1
+ 195 1595
+ 195 1
+ 227 1597
= 1596 1598
+ 500 8
+ 500 1
+ 5 1601
= 1600 1602
all 1603
spec 34 93 267
spec 1604 111 1605
spec 1599 114 1606
refl 1591
law 1608
subst 1594 1590 116 1607 1609
+ 195 1587
+ 93 1597
= 1611 1612
spec 1604 109 1605
spec 1613 1486 1614
subst 1589 1591 117 1610 1615
refl 1584
law 1617
subst 1588 1583 117 1616 1618
spec 1613 1487 1614
subst 1582 1584 118 1619 1620
refl 1578
law 1622
subst 1581 1577 118 1621 1623
+ 195 950
+ 78 1597
= 1625 1626
spec 1604 17 1605
spec 1627 1488 1628
subst 1576 1578 119 1624 1629
refl 1572
law 1631
subst 1575 1571 119 1630 1632
+ 195 944
+ 224 1597
= 1634 1635
spec 1604 101 1605
spec 1636 1489 1637
subst 1570 1572 1323 1633 1638
refl 1566
law 1640
subst 1569 1565 1323 1639 1641
spec 1636 1490 1637
subst 1564 1566 1324 1642 1643
refl 1560
law 1645
subst 1563 1559 1324 1644 1646
+ 195 692
+ 222 1597
= 1648 1649
spec 1604 97 1605
spec 1650 1491 1651
subst 1558 1560 1325 1647 1652
refl 1554
law 1654
subst 1557 1553 1325 1653 1655
spec 1650 1492 1651
subst 1552 1554 1326 1656 1657
refl 1548
law 1659
subst 1551 1547 1326 1658 1660
+ 195 495
+ 228 1597
= 1662 1663
spec 1604 112 1605
spec 1664 1493 1665
subst 1546 1548 1327 1661 1666
refl 1542
law 1668
subst 1545 1541 1327 1667 1669
+ 195 487
+ 226 1597
= 1671 1672
spec 1604 110 1605
spec 1673 1494 1674
subst 1540 1542 1328 1670 1675
refl 1536
law 1677
subst 1539 1535 1328 1676 1678
spec 1673 1495 1674
subst 1534 1536 1329 1679 1680
refl 1530
law 1682
subst 1533 1529 1329 1681 1683
+ 195 480
+ 103 1597
= 1685 1686
spec 1604 108 1605
spec 1687 1496 1688
subst 1528 1530 1330 1684 1689
refl 1524
law 1691
subst 1527 1523 1330 1690 1692
+ 195 315
+ 225 1597
= 1694 1695
spec 1604 102 1605
spec 1696 1497 1697
subst 1522 1524 1331 1693 1698
refl 1518
law 1700
subst 1521 1517 1331 1699 1701
+ 195 255
+ 223 1597
= 1703 1704
spec 1604 98 1605
spec 1705 1498 1706
subst 1516 1518 1332 1702 1707
+ 79 193
+ 93 1709
+ 86 243
+ 195 1711
= 1712 1597
= 1711 1
+ 79 192
+ 98 1715
+ 86 242
+ 223 1717
= 1718 255
= 1717 1
+ 79 191
+ 102 1721
+ 86 241
+ 225 1723
= 1724 315
= 1723 1
+ 79 190
+ 108 1727
+ 86 240
+ 103 1729
= 1730 480
= 1729 1
+ 79 189
+ 110 1733
+ 86 239
+ 226 1735
= 1736 487
= 1735 1
+ 79 188
+ 110 1739
+ 86 238
+ 226 1741
= 1742 487
= 1741 1
+ 79 187
+ 112 1745
+ 86 237
+ 228 1747
= 1748 495
= 1747 1
+ 79 186
+ 97 1751
+ 86 236
+ 222 1753
= 1754 692
= 1753 1
+ 79 185
+ 97 1757
+ 86 235
+ 222 1759
= 1760 692
= 1759 1
+ 79 184
+ 101 1763
+ 86 234
+ 224 1765
= 1766 944
= 1765 1
+ 79 183
+ 101 1769
+ 86 233
+ 224 1771
= 1772 944
= 1771 1
+ 79 182
+ 17 1775
+ 86 232
+ 78 1777
= 1778 950
= 1777 1
+ 79 181
+ 109 1781
+ 86 231
+ 93 1783
= 1784 1587
= 1783 1
+ 79 180
+ 109 1787
+ 86 230
+ 93 1789
= 1790 1587
= 1789 1
+ 79 179
+ 111 1793
+ 86 229
+ 227 1795
= 1796 1595
+ 221 1
+ 86 1798
+ 86 1
+ 221 1800
= 1799 1801
+ 76 8
+ 76 1
+ 5 1804
= 1803 1805
all 1806
spec 34 79 267
spec 1807 96 1808
spec 1802 86 1809
refl 1794
law 1811
subst 1797 1793 114 1810 1812
+ 86 1595
+ 227 1800
= 1814 1815
spec 1807 111 1808
spec 1816 179 1817
subst 1792 1794 1486 1813 1818
refl 1788
law 1820
subst 1791 1787 1486 1819 1821
+ 86 1587
+ 93 1800
= 1823 1824
spec 1807 109 1808
spec 1825 180 1826
subst 1786 1788 1487 1822 1827
refl 1782
law 1829
subst 1785 1781 1487 1828 1830
spec 1825 181 1826
subst 1780 1782 1488 1831 1832
refl 1776
law 1834
subst 1779 1775 1488 1833 1835
+ 86 950
+ 78 1800
= 1837 1838
spec 1807 17 1808
spec 1839 182 1840
subst 1774 1776 1489 1836 1841
refl 1770
law 1843
subst 1773 1769 1489 1842 1844
+ 86 944
+ 224 1800
= 1846 1847
spec 1807 101 1808
spec 1848 183 1849
subst 1768 1770 1490 1845 1850
refl 1764
law 1852
subst 1767 1763 1490 1851 1853
spec 1848 184 1849
subst 1762 1764 1491 1854 1855
refl 1758
law 1857
subst 1761 1757 1491 1856 1858
+ 86 692
+ 222 1800
= 1860 1861
spec 1807 97 1808
spec 1862 185 1863
subst 1756 1758 1492 1859 1864
refl 1752
law 1866
subst 1755 1751 1492 1865 1867
spec 1862 186 1863
subst 1750 1752 1493 1868 1869
refl 1746
law 1871
subst 1749 1745 1493 1870 1872
+ 86 495
+ 228 1800
= 1874 1875
spec 1807 112 1808
spec 1876 187 1877
subst 1744 1746 1494 1873 1878
refl 1740
law 1880
subst 1743 1739 1494 1879 1881
+ 86 487
+ 226 1800
= 1883 1884
spec 1807 110 1808
spec 1885 188 1886
subst 1738 1740 1495 1882 1887
refl 1734
law 1889
subst 1737 1733 1495 1888 1890
spec 1885 189 1886
subst 1732 1734 1496 1891 1892
refl 1728
law 1894
subst 1731 1727 1496 1893 1895
+ 86 480
+ 103 1800
= 1897 1898
spec 1807 108 1808
spec 1899 190 1900
subst 1726 1728 1497 1896 1901
refl 1722
law 1903
subst 1725 1721 1497 1902 1904
+ 86 315
+ 225 1800
= 1906 1907
spec 1807 102 1808
spec 1908 191 1909
subst 1720 1722 1498 1905 1910
refl 1716
law 1912
subst 1719 1715 1498 1911 1913
+ 86 255
+ 223 1800
= 1915 1916
spec 1807 98 1808
spec 1917 192 1918
subst 1714 1716 1499 1914 1919
refl 1710
law 1921
subst 1713 1709 1499 1920 1922
+ 206 1
+ 195 1800
= 1924 1925
+ 500 5
+ 1927 1
= 1928 1600
all 1929
spec 23 93 267
spec 1930 79 1931
spec 1926 193 1932
subst 1485 1710 1500 1923 1933
subst 1485 1500 1332 1708 1934
refl 1481
law 1936
subst 1484 1480 1332 1935 1937
+ 207 1
+ 204 1924
= 1939 1940
+ 424 5
+ 1942 1
= 1943 1403
all 1944
spec 23 106 267
spec 1945 164 1946
spec 1941 193 1947
subst 1322 1481 1333 1938 1948
subst 1322 1333 1204 1479 1949
refl 1318
law 1951
subst 1321 1317 1204 1950 1952
+ 208 1
+ 201 1939
= 1954 1955
+ 96 5
+ 1957 1
= 1958 1112
all 1959
spec 23 103 267
spec 1960 165 1961
spec 1956 193 1962
subst 1194 1318 1205 1953 1963
subst 1194 1205 1041 1316 1964
refl 1190
law 1966
subst 1193 1189 1041 1965 1967
+ 209 1
+ 201 1954
= 1969 1970
spec 1960 166 1961
spec 1971 193 1972
subst 1031 1190 1042 1968 1973
subst 1031 1042 878 1188 1974
refl 1027
law 1976
subst 1030 1026 878 1975 1977
+ 210 1
+ 17 1969
= 1979 1980
+ 78 5
+ 1982 1
= 1983 949
all 1984
spec 23 5 267
spec 1985 167 1986
spec 1981 193 1987
subst 868 1027 879 1978 1988
subst 868 879 774 1025 1989
refl 864
law 1991
subst 867 863 774 1990 1992
+ 211 1
+ 198 1979
= 1994 1995
+ 260 5
+ 1997 1
= 1998 698
all 1999
spec 23 99 267
spec 2000 168 2001
spec 1996 193 2002
subst 766 864 775 1993 2003
subst 766 775 640 862 2004
refl 762
law 2006
subst 765 761 640 2005 2007
+ 212 1
+ 198 1994
= 2009 2010
spec 2000 169 2001
spec 2011 193 2012
subst 632 762 641 2008 2013
subst 632 641 562 760 2014
refl 628
law 2016
subst 631 627 562 2015 2017
+ 213 1
+ 196 2009
= 2019 2020
+ 501 5
+ 2022 1
= 2023 502
all 2024
spec 23 94 267
spec 2025 170 2026
spec 2021 193 2027
subst 556 628 563 2018 2028
subst 556 563 454 626 2029
refl 552
law 2031
subst 555 551 454 2030 2032
+ 214 1
+ 196 2019
= 2034 2035
spec 2025 171 2026
spec 2036 193 2037
subst 448 552 455 2033 2038
subst 448 455 408 550 2039
refl 444
law 2041
subst 447 443 408 2040 2042
+ 215 1
+ 205 2034
= 2044 2045
+ 425 5
+ 2047 1
= 2048 426
all 2049
spec 23 107 267
spec 2050 172 2051
spec 2046 193 2052
subst 406 444 409 2043 2053
subst 406 409 384 442 2054
refl 402
law 2056
subst 405 401 384 2055 2057
+ 216 1
+ 202 2044
= 2059 2060
+ 359 5
+ 2062 1
= 2063 360
all 2064
spec 23 104 267
spec 2065 173 2066
spec 2061 193 2067
subst 382 402 385 2058 2068
subst 382 385 344 400 2069
refl 378
law 2071
subst 381 377 344 2070 2072
+ 217 1
+ 202 2059
= 2074 2075
spec 2065 174 2066
spec 2076 193 2077
subst 342 378 345 2073 2078
subst 342 345 278 376 2079
refl 338
law 2081
subst 341 337 278 2080 2082
+ 218 1
+ 200 2074
= 2084 2085
+ 109 5
+ 2087 1
= 2088 320
all 2089
spec 23 52 267
spec 2090 175 2091
spec 2086 193 2092
subst 276 338 279 2083 2093
subst 276 279 253 336 2094
refl 272
law 2096
subst 275 271 253 2095 2097
+ 219 1
+ 199 2084
= 2099 2100
+ 261 5
+ 2102 1
= 2103 262
all 2104
spec 23 100 267
spec 2105 176 2106
spec 2101 193 2107
subst 252 272 254 2098 2108
subst 252 254 142 270 2109
refl 247
law 2111
subst 251 246 142 2110 2112
+ 220 1
+ 197 2099
= 2114 2115
* 17 501
+ 2117 5
+ 2118 1
+ 2117 8
= 2119 2120
all 2121
spec 23 95 267
spec 2122 177 2123
spec 2116 193 2124
subst 245 247 143 2113 2125
+ 178 155
+ 220 160
= 2128 2114
= 160 1
+ 109 86
+ 17 2131
+ 101 2132
* 1 78
+ 2134 78
+ 1 2135
+ 39 2136
* 2133 2137
+ 93 76
+ 78 2139
+ 224 2140
* 5 79
+ 2142 79
+ 5 2143
+ 39 2144
* 2141 2145
= 2146 1
+ 97 101
+ 102 2148
+ 98 2149
+ 97 184
+ 112 2151
+ 110 2152
+ 110 2153
+ 108 2154
+ 2150 2155
+ 222 224
+ 225 2157
+ 223 2158
+ 222 234
+ 228 2160
+ 226 2161
+ 226 2162
+ 103 2163
+ 2159 2164
= 2165 1
+ 2149 2155
+ 98 2167
+ 2158 2164
+ 223 2169
= 2170 255
= 2169 1
+ 2148 2155
+ 102 2173
+ 2157 2164
+ 225 2175
= 2176 315
= 2175 1
+ 112 186
+ 110 2179
+ 110 2180
+ 108 2181
+ 97 2182
+ 228 236
+ 226 2184
+ 226 2185
+ 103 2186
+ 222 2187
= 2188 1
+ 97 2181
+ 108 2190
+ 222 2186
+ 103 2192
= 2193 480
= 2192 1
+ 97 2180
+ 110 2196
+ 222 2185
+ 226 2198
= 2199 487
= 2198 1
+ 97 2179
+ 110 2202
+ 222 2184
+ 226 2204
= 2205 487
+ 222 495
+ 228 692
= 2207 2208
v n7
* 86 2210
* 17 2211
+ 2212 8
+ 2212 1
+ 5 2214
= 2213 2215
all 2216
spec 34 97 267
spec 2217 112 2218
spec 2209 186 2219
refl 2203
law 2221
subst 2206 2202 188 2220 2222
+ 222 487
+ 226 692
= 2224 2225
spec 2217 110 2218
spec 2226 2179 2227
subst 2201 2203 189 2223 2228
refl 2197
law 2230
subst 2200 2196 189 2229 2231
spec 2226 2180 2227
subst 2195 2197 190 2232 2233
refl 2191
law 2235
subst 2194 2190 190 2234 2236
+ 222 480
+ 103 692
= 2238 2239
spec 2217 108 2218
spec 2240 2181 2241
subst 2189 2191 191 2237 2242
+ 101 2155
+ 97 2244
+ 224 2164
+ 222 2246
= 2247 692
= 2246 1
+ 101 2154
+ 108 2250
+ 224 2163
+ 103 2252
= 2253 480
= 2252 1
+ 101 2153
+ 110 2256
+ 224 2162
+ 226 2258
= 2259 487
= 2258 1
+ 101 2152
+ 110 2262
+ 224 2161
+ 226 2264
= 2265 487
= 2264 1
+ 101 2151
+ 112 2268
+ 224 2160
+ 228 2270
= 2271 495
+ 224 692
+ 222 944
= 2273 2274
* 17 2210
+ 2276 8
+ 2276 1
+ 5 2278
= 2277 2279
all 2280
spec 34 101 267
spec 2281 97 2282
spec 2275 184 2283
refl 2269
law 2285
subst 2272 2268 186 2284 2286
+ 224 495
+ 228 944
= 2288 2289
spec 2281 112 2282
spec 2290 2151 2291
subst 2267 2269 2179 2287 2292
refl 2263
law 2294
subst 2266 2262 2179 2293 2295
+ 224 487
+ 226 944
= 2297 2298
spec 2281 110 2282
spec 2299 2152 2300
subst 2261 2263 2180 2296 2301
refl 2257
law 2303
subst 2260 2256 2180 2302 2304
spec 2299 2153 2300
subst 2255 2257 2181 2305 2306
refl 2251
law 2308
subst 2254 2250 2181 2307 2309
+ 224 480
+ 103 944
= 2311 2312
spec 2281 108 2282
spec 2313 2154 2314
subst 2249 2251 2182 2310 2315
refl 2245
law 2317
subst 2248 2244 2182 2316 2318
+ 2157 1
= 2320 2274
+ 2212 5
+ 2322 1
= 2323 2213
all 2324
spec 23 97 267
spec 2325 101 2326
spec 2321 2155 2327
subst 2178 2245 2183 2319 2328
subst 2178 2183 191 2243 2329
refl 2174
law 2331
subst 2177 2173 191 2330 2332
+ 2158 1
+ 225 2320
= 2334 2335
* 17 2276
+ 2337 5
+ 2338 1
+ 2337 8
= 2339 2340
all 2341
spec 23 102 267
spec 2342 2148 2343
spec 2336 2155 2344
subst 2172 2174 192 2333 2345
refl 2168
law 2347
subst 2171 2167 192 2346 2348
+ 2159 1
+ 223 2334
= 2350 2351
* 17 2212
+ 2353 5
+ 2354 1
+ 2353 8
= 2355 2356
all 2357
spec 23 98 267
spec 2358 2149 2359
spec 2352 2155 2360
subst 2166 2168 193 2349 2361
* 101 2137
* 2132 2137
+ 2363 2364
* 224 2145
* 2140 2145
+ 2366 2367
= 2368 1
+ 2150 2364
+ 2159 2367
= 2371 2350
= 2367 1
+ 17 109
+ 110 2374
+ 108 2375
+ 101 181
+ 97 2377
+ 112 2378
+ 110 2379
+ 2376 2380
+ 78 93
+ 226 2382
+ 103 2383
+ 224 231
+ 222 2385
+ 228 2386
+ 226 2387
+ 2384 2388
= 2389 1
+ 2375 2380
+ 108 2391
+ 2383 2388
+ 103 2393
= 2394 480
= 2393 1
+ 2374 2380
+ 110 2397
+ 2382 2388
+ 226 2399
= 2400 487
= 2399 1
+ 101 182
+ 97 2403
+ 112 2404
+ 110 2405
+ 17 2406
+ 224 232
+ 222 2408
+ 228 2409
+ 226 2410
+ 78 2411
= 2412 1
+ 17 2405
+ 110 2414
+ 78 2410
+ 226 2416
= 2417 487
= 2416 1
+ 17 2404
+ 112 2420
+ 78 2409
+ 228 2422
= 2423 495
= 2422 1
+ 17 2403
+ 97 2426
+ 78 2408
+ 222 2428
= 2429 692
+ 78 944
+ 224 950
= 2431 2432
+ 79 8
+ 79 1
+ 5 2435
= 2434 2436
all 2437
spec 34 17 267
spec 2438 101 2439
spec 2433 182 2440
refl 2427
law 2442
subst 2430 2426 184 2441 2443
+ 78 692
+ 222 950
= 2445 2446
spec 2438 97 2439
spec 2447 2403 2448
subst 2425 2427 2151 2444 2449
refl 2421
law 2451
subst 2424 2420 2151 2450 2452
+ 78 495
+ 228 950
= 2454 2455
spec 2438 112 2439
spec 2456 2404 2457
subst 2419 2421 2152 2453 2458
refl 2415
law 2460
subst 2418 2414 2152 2459 2461
+ 78 487
+ 226 950
= 2463 2464
spec 2438 110 2439
spec 2465 2405 2466
subst 2413 2415 2153 2462 2467
+ 109 2380
+ 17 2469
+ 93 2388
+ 78 2471
= 2472 950
= 2471 1
+ 109 2379
+ 110 2475
+ 93 2387
+ 226 2477
= 2478 487
= 2477 1
+ 109 2378
+ 112 2481
+ 93 2386
+ 228 2483
= 2484 495
= 2483 1
+ 109 2377
+ 97 2487
+ 93 2385
+ 222 2489
= 2490 692
+ 93 944
+ 224 1587
= 2492 2493
+ 195 8
+ 5 1597
= 2495 2496
all 2497
spec 34 109 267
spec 2498 101 2499
spec 2494 181 2500
refl 2488
law 2502
subst 2491 2487 2403 2501 2503
+ 93 692
+ 222 1587
= 2505 2506
spec 2498 97 2499
spec 2507 2377 2508
subst 2486 2488 2404 2504 2509
refl 2482
law 2511
subst 2485 2481 2404 2510 2512
+ 93 495
+ 228 1587
= 2514 2515
spec 2498 112 2499
spec 2516 2378 2517
subst 2480 2482 2405 2513 2518
refl 2476
law 2520
subst 2479 2475 2405 2519 2521
+ 93 487
+ 226 1587
= 2523 2524
spec 2498 110 2499
spec 2525 2379 2526
subst 2474 2476 2406 2522 2527
refl 2470
law 2529
subst 2473 2469 2406 2528 2530
+ 2382 1
+ 78 1587
= 2532 2533
+ 79 5
+ 2535 1
= 2536 2434
all 2537
spec 23 17 267
spec 2538 109 2539
spec 2534 2380 2540
subst 2402 2470 2407 2531 2541
subst 2402 2407 2153 2468 2542
refl 2398
law 2544
subst 2401 2397 2153 2543 2545
+ 2383 1
+ 226 2532
= 2547 2548
* 17 195
+ 2550 5
+ 2551 1
+ 2550 8
= 2552 2553
all 2554
spec 23 110 267
spec 2555 2374 2556
spec 2549 2380 2557
subst 2396 2398 2154 2546 2558
refl 2392
law 2560
subst 2395 2391 2154 2559 2561
+ 2384 1
+ 103 2547
= 2563 2564
+ 201 5
+ 2566 1
+ 201 8
= 2567 2568
all 2569
spec 23 108 267
spec 2570 2375 2571
spec 2565 2380 2572
subst 2390 2392 2155 2562 2573
* 17 2137
* 2131 2137
+ 2575 2576
* 78 2145
* 2139 2145
+ 2578 2579
= 2580 1
+ 2376 2576
+ 2384 2579
= 2583 2563
= 2579 1
+ 109 111
+ 112 2586
+ 110 2587
+ 101 179
+ 97 2589
+ 2588 2590
+ 93 227
+ 228 2592
+ 226 2593
+ 224 229
+ 222 2595
+ 2594 2596
= 2597 1
+ 2587 2590
+ 110 2599
+ 2593 2596
+ 226 2601
= 2602 487
= 2601 1
+ 2586 2590
+ 112 2605
+ 2592 2596
+ 228 2607
= 2608 495
= 2607 1
+ 101 180
+ 97 2611
+ 109 2612
+ 224 230
+ 222 2614
+ 93 2615
= 2616 1
+ 109 2611
+ 97 2618
+ 93 2614
+ 222 2620
= 2621 692
spec 2494 180 2500
refl 2619
law 2624
subst 2622 2618 2377 2623 2625
spec 2507 2611 2508
subst 2617 2619 2378 2626 2627
+ 111 2590
+ 109 2629
+ 227 2596
+ 93 2631
= 2632 1587
= 2631 1
+ 111 2589
+ 97 2635
+ 227 2595
+ 222 2637
= 2638 692
+ 227 944
+ 224 1595
= 2640 2641
* 79 423
+ 2643 8
+ 2643 1
+ 5 2645
= 2644 2646
all 2647
spec 34 111 267
spec 2648 101 2649
spec 2642 179 2650
refl 2636
law 2652
subst 2639 2635 2611 2651 2653
+ 227 692
+ 222 1595
= 2655 2656
spec 2648 97 2649
spec 2657 2589 2658
subst 2634 2636 2612 2654 2659
refl 2630
law 2661
subst 2633 2629 2612 2660 2662
+ 2592 1
+ 93 1595
= 2664 2665
+ 195 5
+ 2667 1
= 2668 2495
all 2669
spec 23 109 267
spec 2670 111 2671
spec 2666 2590 2672
subst 2610 2630 2613 2663 2673
subst 2610 2613 2378 2628 2674
refl 2606
law 2676
subst 2609 2605 2378 2675 2677
+ 2593 1
+ 228 2664
= 2679 2680
* 17 2643
+ 2682 5
+ 2683 1
+ 2682 8
= 2684 2685
all 2686
spec 23 112 267
spec 2687 2586 2688
spec 2681 2590 2689
subst 2604 2606 2379 2678 2690
refl 2600
law 2692
subst 2603 2599 2379 2691 2693
+ 2594 1
+ 226 2679
= 2695 2696
spec 2555 2587 2556
spec 2697 2590 2698
subst 2598 2600 2380 2694 2699
* 109 2137
* 86 2137
+ 2701 2702
* 93 2145
* 76 2145
+ 2704 2705
= 2706 1
+ 2588 2702
+ 2594 2705
= 2709 2695
= 2705 1
+ 101 96
+ 97 2712
+ 86 2713
+ 224 221
+ 222 2715
+ 76 2716
= 2717 1
+ 86 2712
+ 97 2719
+ 76 2715
+ 222 2721
= 2722 692
= 2721 1
+ 86 96
+ 101 2725
+ 76 221
+ 224 2727
= 2728 944
+ 1 76
= 1804 2730
spec 15 86 267
spec 2731 96 2732
refl 2726
law 2734
subst 2729 2725 179 2733 2735
+ 76 944
+ 224 1804
= 2737 2738
+ 2210 8
+ 2210 1
+ 5 2741
= 2740 2742
all 2743
spec 34 86 267
spec 2744 101 2745
spec 2739 96 2746
subst 2724 2726 2589 2736 2747
refl 2720
law 2749
subst 2723 2719 2589 2748 2750
+ 76 692
+ 222 1804
= 2752 2753
spec 2744 97 2745
spec 2754 2712 2755
subst 2718 2720 2590 2751 2756
* 86 39
* 86 2136
+ 2758 2759
* 76 39
* 76 2144
+ 2761 2762
= 2763 1
+ 86 2759
+ 76 2762
= 2766 1804
= 2762 1
+ 97 96
+ 101 2769
spec 2275 96 2283
* 86 1
* 86 2135
+ 2772 2773
* 76 5
* 76 2143
+ 2775 2776
= 2777 1
+ 101 2773
+ 224 2776
= 2780 944
= 2776 1
* 86 2134
* 86 78
+ 2783 2784
* 76 2142
* 76 79
+ 2786 2787
= 2788 1
+ 97 2784
+ 222 2787
= 2791 692
* 76 1
* 1 76
= 2793 2794
spec 54 86 267
spec 2795 78 2796
refl 2790
law 2798
subst 2792 2784 96 2797 2799
+ 1 2787
= 2788 2801
= 2786 1
* 1 2784
* 5 2787
= 2805 47
refl 2804
law 2807
subst 2806 2784 96 2797 2808
* 101 78
* 224 1
* 5 2793
= 2811 2812
spec 74 1 267
spec 73 86 2814
spec 2813 78 2815
* 2772 78
* 2775 79
= 2818 99
spec 2795 1 2796
refl 2817
law 2821
subst 2819 2772 101 2820 2822
= 1 2818
* 2775 1
* 76 47
= 2825 2826
* 2210 5
* 2828 1
* 2210 47
= 2829 2830
all 2831
spec 74 86 267
spec 2832 1 2833
spec 2827 78 2834
subst 2824 2817 2783 2835 2822
subst 2803 2817 2810 2823 2836
subst 2803 2810 2804 2816 2837
subst 2803 2804 97 2809 2838
refl 2785
law 2840
subst 2802 2783 97 2839 2841
subst 2789 2790 2769 2800 2842
+ 2142 1
* 76 2844
+ 2786 2793
= 2845 2846
* 2210 8
* 2210 1
+ 2828 2849
= 2848 2850
all 2851
spec 62 86 267
spec 2852 2134 2853
spec 2847 78 2854
subst 2782 2785 2769 2843 2855
refl 2779
law 2857
subst 2781 2773 2769 2856 2858
+ 1 2776
= 2777 2860
refl 2774
law 2862
subst 2861 2772 101 2820 2863
subst 2778 2779 2770 2859 2864
* 76 8
+ 2775 2793
= 2866 2867
spec 2852 1 2853
spec 2868 2135 2869
subst 2768 2774 2770 2865 2870
subst 2768 2770 2713 2771 2871
refl 2765
law 2873
subst 2767 2759 2713 2872 2874
+ 1 2762
= 2763 2876
spec 41 86 267
refl 2760
law 2879
subst 2877 2758 86 2878 2880
subst 2764 2765 2714 2875 2881
+ 39 1
* 76 2883
+ 2761 2793
= 2884 2885
spec 2852 39 2853
spec 2886 2136 2887
subst 2711 2760 2714 2882 2888
subst 2711 2714 2590 2757 2889
refl 2708
law 2891
subst 2710 2702 2590 2890 2892
+ 1 2705
= 2706 2894
= 2704 1
+ 112 111
+ 110 2897
+ 109 2898
+ 228 227
+ 226 2900
+ 93 2901
= 2902 1
+ 109 2897
+ 110 2904
+ 93 2900
+ 226 2906
= 2907 487
spec 2516 111 2517
refl 2905
law 2910
subst 2908 2904 2587 2909 2911
spec 2525 2897 2526
subst 2903 2905 2588 2912 2913
* 109 39
* 109 2136
+ 2915 2916
* 93 39
* 93 2144
+ 2918 2919
= 2920 1
+ 109 2916
+ 93 2919
= 2923 1587
= 2919 1
* 109 1
* 109 2135
+ 2926 2927
* 93 5
* 93 2143
+ 2929 2930
= 2931 1
+ 110 2927
+ 226 2930
= 2934 487
= 2930 1
* 109 2134
* 109 78
+ 2937 2938
* 93 2142
* 93 79
+ 2940 2941
= 2942 1
+ 112 2938
+ 228 2941
= 2945 495
* 93 1
* 79 1
* 78 2948
= 2947 2949
* 79 5
* 2951 1
* 79 47
= 2952 2953
all 2954
spec 74 17 267
spec 2955 78 2956
spec 2950 78 2957
refl 2944
law 2959
subst 2946 2938 111 2958 2960
+ 1 2941
= 2942 2962
= 2940 1
* 1 105
* 17 2965
* 5 203
* 78 2967
= 2968 1
* 108 105
* 103 1
* 78 1
* 5 2972
= 2971 2973
spec 73 17 2814
spec 2974 105 2975
* 58 105
* 78 5
* 2978 203
* 1 203
= 2979 2980
= 2972 2134
spec 54 17 267
spec 2982 1 2983
refl 2977
law 2985
subst 2981 58 108 2984 2986
= 1 2979
* 2978 1
* 78 47
= 2989 2990
spec 2955 1 2956
spec 2991 105 2992
subst 2988 2977 2966 2993 2986
subst 2969 2977 2970 2987 2994
subst 2969 2970 112 2976 2995
* 78 2134
* 17 2997
* 79 2142
* 78 2999
= 3000 2972
= 2999 1
* 2134 78
* 2142 1
* 5 2948
= 3004 3005
spec 73 78 2814
spec 3006 78 3007
* 2972 78
* 2951 79
= 3010 99
= 2948 99
spec 54 78 267
spec 3012 1 3013
refl 3009
law 3015
subst 3011 2972 2134 3014 3016
= 1 3010
* 86 5
* 3019 1
* 86 47
= 3020 3021
all 3022
spec 74 78 267
spec 3023 1 3024
spec 2954 78 3025
subst 3018 3009 2997 3026 3016
subst 3002 3009 3003 3017 3027
subst 3002 3003 2965 3008 3028
refl 2998
law 3030
subst 3001 2997 2965 3029 3031
spec 2950 2134 2957
subst 2964 2998 2966 3032 3033
subst 2964 2966 112 2996 3034
refl 2939
law 3036
subst 2963 2937 112 3035 3037
subst 2943 2944 2897 2961 3038
* 93 2844
+ 2940 2947
= 3040 3041
* 195 8
* 195 5
* 195 1
+ 3044 3045
= 3043 3046
all 3047
spec 62 109 267
spec 3048 2134 3049
spec 3042 78 3050
subst 2936 2939 2897 3039 3051
refl 2933
law 3053
subst 2935 2927 2897 3052 3054
+ 1 2930
= 2931 3056
= 2929 1
* 17 2134
* 78 2142
= 3060 1
* 108 78
spec 2974 78 2975
* 58 78
* 2978 79
= 3065 99
refl 3064
law 3067
subst 3066 58 108 2984 3068
= 1 3065
spec 2991 78 2992
subst 3070 3064 3059 3071 3068
subst 3061 3064 3062 3069 3072
subst 3061 3062 110 3063 3073
* 17 2972
* 78 2951
= 3076 2972
refl 3075
law 3078
subst 3077 2972 2134 3014 3079
spec 2950 1 2957
subst 3058 3075 3059 3080 3081
subst 3058 3059 110 3074 3082
refl 2928
law 3084
subst 3057 2926 110 3083 3085
subst 2932 2933 2898 3055 3086
* 93 8
+ 2929 2947
= 3088 3089
spec 3048 1 3049
spec 3090 2135 3091
subst 2925 2928 2898 3087 3092
refl 2922
law 3094
subst 2924 2916 2898 3093 3095
+ 1 2919
= 2920 3097
spec 41 109 267
refl 2917
law 3100
subst 3098 2915 109 3099 3101
subst 2921 2922 2899 3096 3102
* 93 2883
+ 2918 2947
= 3104 3105
spec 3048 39 3049
spec 3106 2136 3107
subst 2896 2917 2899 3103 3108
subst 2896 2899 2588 2914 3109
refl 2703
law 3111
subst 2895 2701 2588 3110 3112
subst 2707 2708 2591 2893 3113
* 2139 1
+ 2947 2793
= 3115 3116
* 2667 1
+ 3045 47
= 3118 3119
all 3120
spec 68 109 267
spec 3121 86 3122
spec 3117 2137 3123
subst 2585 2703 2591 3114 3124
subst 2585 2591 2380 2700 3125
refl 2582
law 3127
subst 2584 2576 2380 3126 3128
+ 1 2579
= 2580 3130
= 2578 1
+ 110 109
+ 108 3133
+ 17 3134
+ 226 93
+ 103 3136
+ 78 3137
= 3138 1
+ 17 3133
+ 108 3140
+ 78 3136
+ 103 3142
= 3143 480
spec 2465 109 2466
refl 3141
law 3146
subst 3144 3140 2375 3145 3147
+ 78 480
+ 103 950
= 3149 3150
spec 2438 108 2439
spec 3151 3133 3152
subst 3139 3141 2376 3148 3153
* 17 39
* 17 2136
+ 3155 3156
* 78 39
* 78 2144
+ 3158 3159
= 3160 1
+ 17 3156
+ 78 3159
= 3163 950
= 3159 1
* 17 2135
+ 58 3166
* 78 2143
+ 2978 3168
= 3169 1
+ 108 3166
+ 103 3168
= 3172 480
= 3168 1
+ 3059 109
+ 3060 93
+ 1 93
= 3176 3177
refl 3175
law 3179
subst 3178 3059 110 3074 3180
* 78 2844
+ 3060 2972
= 3182 3183
* 79 8
+ 2951 2948
= 3185 3186
all 3187
spec 62 17 267
spec 3188 2134 3189
spec 3184 78 3190
subst 3174 3175 3133 3181 3191
refl 3171
law 3193
subst 3173 3166 3133 3192 3194
+ 1 3168
= 3169 3196
refl 3167
law 3198
subst 3197 58 108 2984 3199
subst 3170 3171 3134 3195 3200
* 78 8
+ 2978 2972
= 3202 3203
spec 3188 1 3189
spec 3204 2135 3205
subst 3165 3167 3134 3201 3206
refl 3162
law 3208
subst 3164 3156 3134 3207 3209
+ 1 3159
= 3160 3211
spec 41 17 267
refl 3157
law 3214
subst 3212 3155 17 3213 3215
subst 3161 3162 3135 3210 3216
* 78 2883
+ 3158 2972
= 3218 3219
spec 3188 39 3189
spec 3220 2136 3221
subst 3132 3157 3135 3217 3222
subst 3132 3135 2376 3154 3223
refl 2577
law 3225
subst 3131 2575 2376 3224 3226
subst 2581 2582 2381 3129 3227
* 2140 1
+ 2972 3115
= 3229 3230
* 2535 1
+ 2948 47
= 3232 3233
all 3234
spec 68 17 267
spec 3235 2131 3236
spec 3231 2137 3237
subst 2373 2577 2381 3228 3238
subst 2373 2381 2155 2574 3239
refl 2370
law 3241
subst 2372 2364 2155 3240 3242
+ 1 2367
= 2368 3244
= 2366 1
+ 102 97
+ 98 3247
+ 101 3248
+ 225 222
+ 223 3250
+ 224 3251
= 3252 1
+ 101 3247
+ 98 3254
+ 224 3250
+ 223 3256
= 3257 255
= 3256 1
+ 101 97
+ 102 3260
+ 224 222
+ 225 3262
= 3263 315
+ 1 224
= 944 3265
spec 15 101 267
spec 3266 97 3267
refl 3261
law 3269
subst 3264 3260 2148 3268 3270
+ 224 315
+ 225 944
= 3272 3273
spec 2281 102 2282
spec 3274 97 3275
subst 3259 3261 2149 3271 3276
refl 3255
law 3278
subst 3258 3254 2149 3277 3279
+ 224 255
+ 223 944
= 3281 3282
spec 2281 98 2282
spec 3283 3247 3284
subst 3253 3255 2150 3280 3285
* 101 39
* 101 2136
+ 3287 3288
* 224 39
* 224 2144
+ 3290 3291
= 3292 1
+ 101 3288
+ 224 3291
= 3295 944
= 3291 1
+ 98 97
+ 102 3298
+ 225 255
+ 223 315
= 3300 3301
+ 2337 1
+ 5 3303
= 2340 3304
all 3305
spec 34 102 267
spec 3306 98 3307
spec 3302 97 3308
* 101 1
* 101 2135
+ 3310 3311
* 224 5
* 224 2143
+ 3313 3314
= 3315 1
+ 102 3311
+ 225 3314
= 3318 315
= 3314 1
* 101 2134
+ 3321 2810
* 224 2142
* 224 79
+ 3323 3324
= 3325 1
+ 98 2810
+ 223 3324
= 3328 255
= 3324 1
subst 3330 2804 97 2809 2816
refl 3327
law 3332
subst 3329 2810 97 3331 3333
+ 1 3324
= 3325 3335
= 3323 1
* 1 2783
* 5 2786
= 3339 47
refl 3338
law 3341
subst 3340 2783 97 2839 3342
spec 2813 2134 2815
subst 3337 3338 98 3343 3344
refl 3322
law 3346
subst 3336 3321 98 3345 3347
subst 3326 3327 3298 3334 3348
* 224 2844
+ 3323 2811
= 3350 3351
* 2276 8
* 2276 5
* 2276 1
+ 3354 3355
= 3353 3356
all 3357
spec 62 101 267
spec 3358 2134 3359
spec 3352 78 3360
subst 3320 3322 3298 3349 3361
refl 3317
law 3363
subst 3319 3311 3298 3362 3364
+ 1 3314
= 3315 3366
= 3313 1
* 1 2772
* 5 2775
= 3370 47
refl 3369
law 3372
subst 3371 2772 101 2820 3373
spec 2813 1 2815
subst 3368 3369 102 3374 3375
refl 3312
law 3377
subst 3367 3310 102 3376 3378
subst 3316 3317 3299 3365 3379
* 224 8
+ 3313 2811
= 3381 3382
spec 3358 1 3359
spec 3383 2135 3384
subst 3297 3312 3299 3380 3385
subst 3297 3299 3248 3309 3386
refl 3294
law 3388
subst 3296 3288 3248 3387 3389
+ 1 3291
= 3292 3391
spec 41 101 267
refl 3289
law 3394
subst 3392 3287 101 3393 3395
subst 3293 3294 3249 3390 3396
* 224 2883
+ 3290 2811
= 3398 3399
spec 3358 39 3359
spec 3400 2136 3401
subst 3246 3289 3249 3397 3402
subst 3246 3249 2150 3286 3403
refl 2365
law 3405
subst 3245 2363 2150 3404 3406
subst 2369 2370 2156 3243 3407
* 2141 1
+ 2811 3229
= 3409 3410
+ 2276 5
* 3412 1
+ 3355 47
= 3413 3414
all 3415
spec 68 101 267
spec 3416 2132 3417
spec 3411 2137 3418
subst 2147 2365 2156 3408 3419
subst 2147 2156 193 2362 3420
* 2133 154
* 2141 89
= 3423 3409
= 89 1
+ 39 78
* 3426 2883
+ 39 79
+ 39 5
* 3428 3429
= 3430 1
+ 2883 2135
+ 3429 1
+ 39 8
= 3433 3434
all 3435
spec 23 39 267
spec 3436 1 3437
spec 3435 2135 3438
* 39 2883
+ 3440 3218
* 39 3429
* 79 3429
+ 3442 3443
= 3444 1
+ 2883 3218
+ 3429 3443
= 3447 3433
= 3443 1
+ 78 2134
+ 1 79
= 2435 3451
spec 15 78 267
spec 3452 2134 3453
* 79 39
+ 3455 2951
= 3456 1
+ 78 2972
+ 79 2951
= 3459 2435
refl 3458
law 3461
subst 3460 2972 2134 3014 3462
+ 1 2951
= 3456 3464
spec 41 78 267
refl 3219
law 3467
subst 3465 3158 78 3466 3468
subst 3457 3458 3450 3463 3469
* 79 2883
+ 3455 2948
= 3471 3472
* 86 8
+ 3019 2772
= 3474 3475
all 3476
spec 62 78 267
spec 3477 39 3478
spec 3473 1 3479
subst 3449 3219 3450 3470 3480
subst 3449 3450 2135 3454 3481
refl 3446
law 3483
subst 3448 3218 2135 3482 3484
+ 1 3443
= 3444 3486
= 3442 1
* 39 39
+ 3489 43
* 39 5
+ 3489 3491
= 3492 1
+ 39 43
+ 39 3491
= 3495 2883
spec 44 1 267
refl 3494
law 3498
subst 3496 43 1 3497 3499
+ 1 3491
= 3492 3501
spec 44 39 267
refl 3490
law 3504
subst 3502 3489 39 3503 3505
subst 3493 3494 2883 3500 3506
= 3440 3490
* 39 8
+ 3491 43
= 3509 3510
all 3511
spec 62 39 267
spec 3512 39 3513
spec 3508 1 3514
subst 3488 3490 2883 3507 3515
refl 3441
law 3517
subst 3487 3440 2883 3516 3518
subst 3445 3446 3432 3485 3519
* 3428 1
+ 43 2948
= 3521 3522
* 3429 1
+ 43 47
= 3524 3525
all 3526
spec 68 39 267
spec 3527 78 3528
spec 3523 2883 3529
subst 3431 3441 3432 3520 3530
subst 3431 3432 2137 3439 3531
* 3426 144
* 3428 6
= 3534 3521
= 6 1
+ 1 39
spec 15 1 267
spec 14 39 3538
+ 5 39
= 1 3540
= 3540 1
+ 1 0
s 3543
+ 5 0
s 3545
= 3546 144
add0 1
law 3548
refl 3544
law 3550
subst 3547 3543 1 3549 3551
addS 1 0
law 3553
subst 3542 3544 144 3552 3554
refl 3537
law 3556
subst 3541 3537 144 3555 3557
subst 3536 3537 2883 3539 3558
refl 3533
law 3560
subst 3535 144 2883 3559 3561
* 1 6
= 89 3563
= 80 1
+ 78 39
spec 3452 39 3453
+ 79 39
= 1 3568
= 3568 1
+ 78 0
s 3571
+ 79 0
s 3573
= 3574 144
add0 78
law 3576
refl 3572
law 3578
subst 3575 3571 78 3577 3579
addS 78 0
law 3581
subst 3570 3572 146 3580 3582
refl 3566
law 3584
subst 3569 3566 146 3583 3585
subst 3565 3566 3426 3567 3586
refl 154
law 3588
subst 3564 146 3426 3587 3589
subst 3425 3533 3427 3562 3590
subst 3425 3427 2137 3532 3591
refl 3422
law 3593
subst 3424 154 2137 3592 3594
* 1 89
= 160 3596
= 159 1
+ 101 86
+ 2374 3599
+ 224 76
+ 2382 3601
= 3602 1
+ 101 2131
+ 17 3604
spec 2433 2131 2440
+ 109 3599
+ 17 3607
+ 93 3601
+ 78 3609
= 3610 950
spec 2494 86 2500
refl 3608
law 3613
subst 3611 3607 3604 3612 3614
spec 2534 3599 2540
subst 3603 3608 3605 3615 3616
subst 3603 3605 2133 3606 3617
+ 2374 152
+ 2382 77
= 3620 2532
= 77 1
* 86 2883
* 76 3429
= 3624 1
+ 86 101
spec 2731 101 2732
+ 2758 2772
+ 2761 2775
= 3629 1
+ 86 2772
+ 76 2775
= 3632 1804
refl 3631
law 3634
subst 3633 2772 101 2820 3635
+ 1 2775
= 3629 3637
refl 3628
law 3639
subst 3638 2758 86 2878 3640
subst 3630 3631 3626 3636 3641
spec 2886 1 2887
subst 3625 3628 3626 3642 3643
subst 3625 3626 3599 3627 3644
= 77 2793
refl 152
law 3647
subst 3646 144 2883 3559 3648
subst 3622 3623 3599 3645 3649
refl 3619
law 3651
subst 3621 152 3599 3650 3652
+ 1 77
= 159 3654
= 81 1
* 17 3426
* 78 3428
= 3658 1
+ 3155 109
+ 3158 93
= 3661 3177
refl 3660
law 3663
subst 3662 3155 17 3213 3664
spec 3220 78 3221
subst 3659 3660 2374 3665 3666
= 81 2972
refl 151
law 3669
subst 3668 146 3426 3587 3670
subst 3656 3657 2374 3667 3671
refl 153
law 3673
subst 3655 151 2374 3672 3674
subst 3598 3619 3600 3653 3675
subst 3598 3600 2133 3618 3676
refl 155
law 3678
subst 3597 153 2133 3677 3679
subst 2130 3422 2138 3595 3680
subst 2130 2138 193 3421 3681
refl 2127
law 3683
subst 2129 155 193 3682 3684
+ 1 160
= 161 3686
= 158 1
+ 103 79
+ 5 3689
+ 99 3690
* 3691 2137
+ 201 86
+ 17 3693
+ 198 3694
* 3695 2145
= 3696 1
+ 94 99
+ 100 3698
+ 95 3699
+ 94 169
+ 107 3701
+ 104 3702
+ 104 3703
+ 52 3704
+ 3700 3705
+ 196 198
+ 199 3707
+ 197 3708
+ 196 211
+ 205 3710
+ 202 3711
+ 202 3712
+ 200 3713
+ 3709 3714
= 3715 1
+ 3699 3705
+ 95 3717
+ 3708 3714
+ 197 3719
= 3720 250
= 3719 1
+ 3698 3705
+ 100 3723
+ 3707 3714
+ 199 3725
= 3726 257
= 3725 1
+ 107 171
+ 104 3729
+ 104 3730
+ 52 3731
+ 94 3732
+ 205 213
+ 202 3734
+ 202 3735
+ 200 3736
+ 196 3737
= 3738 1
+ 94 3731
+ 52 3740
+ 196 3736
+ 200 3742
= 3743 317
= 3742 1
+ 94 3730
+ 104 3746
+ 196 3735
+ 202 3748
= 3749 356
= 3748 1
+ 94 3729
+ 104 3752
+ 196 3734
+ 202 3754
= 3755 356
+ 196 420
+ 205 497
= 3757 3758
spec 506 107 507
spec 3759 171 3760
refl 3753
law 3762
subst 3756 3752 173 3761 3763
+ 196 356
+ 202 497
= 3765 3766
spec 506 104 507
spec 3767 3729 3768
subst 3751 3753 174 3764 3769
refl 3747
law 3771
subst 3750 3746 174 3770 3772
spec 3767 3730 3768
subst 3745 3747 175 3773 3774
refl 3741
law 3776
subst 3744 3740 175 3775 3777
+ 196 317
+ 200 497
= 3779 3780
spec 506 52 507
spec 3781 3731 3782
subst 3739 3741 176 3778 3783
+ 99 3705
+ 94 3785
+ 198 3714
+ 196 3787
= 3788 497
= 3787 1
+ 99 3704
+ 52 3791
+ 198 3713
+ 200 3793
= 3794 317
= 3793 1
+ 99 3703
+ 104 3797
+ 198 3712
+ 202 3799
= 3800 356
= 3799 1
+ 99 3702
+ 104 3803
+ 198 3711
+ 202 3805
= 3806 356
= 3805 1
+ 99 3701
+ 107 3809
+ 198 3710
+ 205 3811
= 3812 420
+ 198 497
+ 196 695
= 3814 3815
spec 702 94 703
spec 3816 169 3817
refl 3810
law 3819
subst 3813 3809 171 3818 3820
+ 198 420
+ 205 695
= 3822 3823
spec 702 107 703
spec 3824 3701 3825
subst 3808 3810 3729 3821 3826
refl 3804
law 3828
subst 3807 3803 3729 3827 3829
+ 198 356
+ 202 695
= 3831 3832
spec 702 104 703
spec 3833 3702 3834
subst 3802 3804 3730 3830 3835
refl 3798
law 3837
subst 3801 3797 3730 3836 3838
spec 3833 3703 3834
subst 3796 3798 3731 3839 3840
refl 3792
law 3842
subst 3795 3791 3731 3841 3843
+ 198 317
+ 200 695
= 3845 3846
spec 702 52 703
spec 3847 3704 3848
subst 3790 3792 3732 3844 3849
refl 3786
law 3851
subst 3789 3785 3732 3850 3852
+ 3707 1
= 3854 3815
spec 2025 99 2026
spec 3855 3705 3856
subst 3728 3786 3733 3853 3857
subst 3728 3733 176 3784 3858
refl 3724
law 3860
subst 3727 3723 176 3859 3861
+ 3708 1
+ 199 3854
= 3863 3864
spec 2105 3698 2106
spec 3865 3705 3866
subst 3722 3724 177 3862 3867
refl 3718
law 3869
subst 3721 3717 177 3868 3870
+ 3709 1
+ 197 3863
= 3872 3873
spec 2122 3699 2123
spec 3874 3705 3875
subst 3716 3718 178 3871 3876
* 99 2137
* 3690 2137
+ 3878 3879
* 198 2145
* 3694 2145
+ 3881 3882
= 3883 1
+ 3700 3879
+ 3709 3882
= 3886 3872
= 3882 1
+ 5 103
+ 104 3889
+ 52 3890
+ 99 166
+ 94 3892
+ 107 3893
+ 104 3894
+ 3891 3895
+ 17 201
+ 202 3897
+ 200 3898
+ 198 208
+ 196 3900
+ 205 3901
+ 202 3902
+ 3899 3903
= 3904 1
+ 3890 3895
+ 52 3906
+ 3898 3903
+ 200 3908
= 3909 317
= 3908 1
+ 3889 3895
+ 104 3912
+ 3897 3903
+ 202 3914
= 3915 356
= 3914 1
+ 99 167
+ 94 3918
+ 107 3919
+ 104 3920
+ 5 3921
+ 198 209
+ 196 3923
+ 205 3924
+ 202 3925
+ 17 3926
= 3927 1
+ 5 3920
+ 104 3929
+ 17 3925
+ 202 3931
= 3932 356
= 3931 1
+ 5 3919
+ 107 3935
+ 17 3924
+ 205 3937
= 3938 420
= 3937 1
+ 5 3918
+ 94 3941
+ 17 3923
+ 196 3943
= 3944 497
+ 17 695
+ 198 25
= 3946 3947
spec 953 99 954
spec 3948 167 3949
refl 3942
law 3951
subst 3945 3941 169 3950 3952
+ 17 497
+ 196 25
= 3954 3955
spec 953 94 954
spec 3956 3918 3957
subst 3940 3942 3701 3953 3958
refl 3936
law 3960
subst 3939 3935 3701 3959 3961
+ 17 420
+ 205 25
= 3963 3964
spec 953 107 954
spec 3965 3919 3966
subst 3934 3936 3702 3962 3967
refl 3930
law 3969
subst 3933 3929 3702 3968 3970
+ 17 356
+ 202 25
= 3972 3973
spec 953 104 954
spec 3974 3920 3975
subst 3928 3930 3703 3971 3976
+ 103 3895
+ 5 3978
+ 201 3903
+ 17 3980
= 3981 25
= 3980 1
+ 103 3894
+ 104 3984
+ 201 3902
+ 202 3986
= 3987 356
= 3986 1
+ 103 3893
+ 107 3990
+ 201 3901
+ 205 3992
= 3993 420
= 3992 1
+ 103 3892
+ 94 3996
+ 201 3900
+ 196 3998
= 3999 497
+ 201 695
+ 198 1109
= 4001 4002
spec 1116 99 1117
spec 4003 166 4004
refl 3997
law 4006
subst 4000 3996 3918 4005 4007
+ 201 497
+ 196 1109
= 4009 4010
spec 1116 94 1117
spec 4011 3892 4012
subst 3995 3997 3919 4008 4013
refl 3991
law 4015
subst 3994 3990 3919 4014 4016
+ 201 420
+ 205 1109
= 4018 4019
spec 1116 107 1117
spec 4020 3893 4021
subst 3989 3991 3920 4017 4022
refl 3985
law 4024
subst 3988 3984 3920 4023 4025
+ 201 356
+ 202 1109
= 4027 4028
spec 1116 104 1117
spec 4029 3894 4030
subst 3983 3985 3921 4026 4031
refl 3979
law 4033
subst 3982 3978 3921 4032 4034
+ 3897 1
+ 17 1109
= 4036 4037
spec 1985 103 1986
spec 4038 3895 4039
subst 3917 3979 3922 4035 4040
subst 3917 3922 3703 3977 4041
refl 3913
law 4043
subst 3916 3912 3703 4042 4044
+ 3898 1
+ 202 4036
= 4046 4047
spec 2065 3889 2066
spec 4048 3895 4049
subst 3911 3913 3704 4045 4050
refl 3907
law 4052
subst 3910 3906 3704 4051 4053
+ 3899 1
+ 200 4046
= 4055 4056
spec 2090 3890 2091
spec 4057 3895 4058
subst 3905 3907 3705 4054 4059
* 5 2137
* 3689 2137
+ 4061 4062
* 17 2145
* 3693 2145
+ 4064 4065
= 4066 1
+ 3891 4062
+ 3899 4065
= 4069 4055
= 4065 1
+ 103 106
+ 107 4072
+ 104 4073
+ 99 164
+ 94 4075
+ 4074 4076
+ 201 204
+ 205 4078
+ 202 4079
+ 198 206
+ 196 4081
+ 4080 4082
= 4083 1
+ 4073 4076
+ 104 4085
+ 4079 4082
+ 202 4087
= 4088 356
= 4087 1
+ 4072 4076
+ 107 4091
+ 4078 4082
+ 205 4093
= 4094 420
= 4093 1
+ 99 165
+ 94 4097
+ 103 4098
+ 198 207
+ 196 4100
+ 201 4101
= 4102 1
+ 103 4097
+ 94 4104
+ 201 4100
+ 196 4106
= 4107 497
spec 4003 165 4004
refl 4105
law 4110
subst 4108 4104 3892 4109 4111
spec 4011 4097 4012
subst 4103 4105 3893 4112 4113
+ 106 4076
+ 103 4115
+ 204 4082
+ 201 4117
= 4118 1109
= 4117 1
+ 106 4075
+ 94 4121
+ 204 4081
+ 196 4123
= 4124 497
+ 204 695
+ 198 1400
= 4126 4127
spec 1407 99 1408
spec 4128 164 4129
refl 4122
law 4131
subst 4125 4121 4097 4130 4132
+ 204 497
+ 196 1400
= 4134 4135
spec 1407 94 1408
spec 4136 4075 4137
subst 4120 4122 4098 4133 4138
refl 4116
law 4140
subst 4119 4115 4098 4139 4141
+ 4078 1
+ 201 1400
= 4143 4144
spec 1960 106 1961
spec 4145 4076 4146
subst 4096 4116 4099 4142 4147
subst 4096 4099 3893 4114 4148
refl 4092
law 4150
subst 4095 4091 3893 4149 4151
+ 4079 1
+ 205 4143
= 4153 4154
spec 2050 4072 2051
spec 4155 4076 4156
subst 4090 4092 3894 4152 4157
refl 4086
law 4159
subst 4089 4085 3894 4158 4160
+ 4080 1
+ 202 4153
= 4162 4163
spec 2065 4073 2066
spec 4164 4076 4165
subst 4084 4086 3895 4161 4166
* 103 2137
* 79 2137
+ 4168 4169
* 201 2145
* 86 2145
+ 4171 4172
= 4173 1
+ 4074 4169
+ 4080 4172
= 4176 4162
= 4172 1
+ 99 93
+ 94 4179
+ 79 4180
+ 198 195
+ 196 4182
+ 86 4183
= 4184 1
+ 79 4179
+ 94 4186
+ 86 4182
+ 196 4188
= 4189 497
= 4188 1
+ 79 93
+ 99 4192
+ 86 195
+ 198 4194
= 4195 695
+ 1 86
= 1800 4197
spec 15 79 267
spec 4198 93 4199
refl 4193
law 4201
subst 4196 4192 164 4200 4202
+ 86 695
+ 198 1800
= 4204 4205
spec 1807 99 1808
spec 4206 93 4207
subst 4191 4193 4075 4203 4208
refl 4187
law 4210
subst 4190 4186 4075 4209 4211
+ 86 497
+ 196 1800
= 4213 4214
spec 1807 94 1808
spec 4215 4179 4216
subst 4185 4187 4076 4212 4217
* 79 2136
+ 3455 4219
* 86 2144
+ 2758 4221
= 4222 1
+ 79 4219
+ 86 4221
= 4225 1800
= 4221 1
+ 94 93
+ 99 4228
spec 3816 93 3817
* 79 2135
+ 2948 4231
* 86 2143
+ 3019 4233
= 4234 1
+ 99 4231
+ 198 4233
= 4237 695
= 4233 1
* 79 2134
* 79 78
+ 4240 4241
* 86 2142
* 86 79
+ 4243 4244
= 4245 1
+ 94 4241
+ 196 4244
= 4248 497
= 2772 101
spec 54 79 267
spec 4250 78 4251
refl 4247
law 4253
subst 4249 4241 93 4252 4254
+ 1 4244
= 4245 4256
= 4243 1
* 1 4241
* 5 4244
= 4260 47
refl 4259
law 4262
subst 4261 4241 93 4252 4263
* 99 78
* 198 1
* 5 2772
= 4266 4267
spec 73 79 2814
spec 4268 78 4269
* 2948 78
* 3019 79
= 4272 99
spec 4250 1 4251
refl 4271
law 4275
subst 4273 2948 99 4274 4276
= 1 4272
all 2827
spec 74 79 267
spec 4279 1 4280
spec 3022 78 4281
subst 4278 4271 4240 4282 4276
subst 4258 4271 4265 4277 4283
subst 4258 4265 4259 4270 4284
subst 4258 4259 94 4264 4285
refl 4242
law 4287
subst 4257 4240 94 4286 4288
subst 4246 4247 4228 4255 4289
* 86 2844
+ 4243 2772
= 4291 4292
all 2868
spec 62 79 267
spec 4294 2134 4295
spec 4293 78 4296
subst 4239 4242 4228 4290 4297
refl 4236
law 4299
subst 4238 4231 4228 4298 4300
+ 1 4233
= 4234 4302
refl 4232
law 4304
subst 4303 2948 99 4274 4305
subst 4235 4236 4229 4301 4306
spec 4294 1 4295
spec 3476 2135 4308
subst 4227 4232 4229 4307 4309
subst 4227 4229 4180 4230 4310
refl 4224
law 4312
subst 4226 4219 4180 4311 4313
+ 1 4221
= 4222 4315
spec 41 79 267
refl 4220
law 4318
subst 4316 3455 79 4317 4319
subst 4223 4224 4181 4314 4320
= 3623 3628
spec 4294 39 4295
spec 4322 2136 4323
subst 4178 4220 4181 4321 4324
subst 4178 4181 4076 4218 4325
refl 4175
law 4327
subst 4177 4169 4076 4326 4328
+ 1 4172
= 4173 4330
= 4171 1
+ 107 106
+ 104 4333
+ 103 4334
+ 205 204
+ 202 4336
+ 201 4337
= 4338 1
+ 103 4333
+ 104 4340
+ 201 4336
+ 202 4342
= 4343 356
spec 4020 106 4021
refl 4341
law 4346
subst 4344 4340 4073 4345 4347
spec 4029 4333 4030
subst 4339 4341 4074 4348 4349
* 103 39
* 103 2136
+ 4351 4352
* 201 39
* 201 2144
+ 4354 4355
= 4356 1
+ 103 4352
+ 201 4355
= 4359 1109
= 4355 1
* 103 2135
+ 2971 4362
* 201 5
* 201 2143
+ 4364 4365
= 4366 1
+ 104 4362
+ 202 4365
= 4369 356
= 4365 1
* 103 2134
* 103 78
+ 4372 4373
* 201 2142
* 201 79
+ 4375 4376
= 4377 1
+ 107 4373
+ 205 4376
= 4380 420
* 201 1
* 17 2948
= 4382 4383
all 2991
spec 74 5 267
spec 4385 78 4386
spec 4384 78 4387
refl 4379
law 4389
subst 4381 4373 106 4388 4390
+ 1 4376
= 4377 4392
= 4375 1
* 5 2965
* 17 2967
= 4396 1
* 52 105
* 200 1
* 5 58
= 4399 4400
spec 73 5 2814
spec 4401 105 4402
* 47 105
* 57 203
= 4405 2980
= 58 108
spec 54 5 267
spec 4407 1 4408
refl 4404
law 4410
subst 4406 47 52 4409 4411
= 1 4405
spec 4385 1 4386
spec 72 105 4414
subst 4413 4404 4395 4415 4411
subst 4397 4404 4398 4412 4416
subst 4397 4398 107 4403 4417
* 5 2997
* 17 2999
= 4420 58
refl 4419
law 4422
subst 4421 2997 2965 3029 4423
spec 4384 2134 4387
subst 4394 4419 4395 4424 4425
subst 4394 4395 107 4418 4426
refl 4374
law 4428
subst 4393 4372 107 4427 4429
subst 4378 4379 4333 4391 4430
* 201 2844
+ 4375 4382
= 4432 4433
* 96 8
* 96 5
* 96 1
+ 4436 4437
= 4435 4438
all 4439
spec 62 103 267
spec 4440 2134 4441
spec 4434 78 4442
subst 4371 4374 4333 4431 4443
refl 4368
law 4445
subst 4370 4362 4333 4444 4446
+ 1 4365
= 4366 4448
= 4364 1
* 5 2134
* 17 2142
= 4452 1
* 52 78
spec 4401 78 4402
* 47 78
* 57 79
= 4457 99
refl 4456
law 4459
subst 4458 47 52 4409 4460
= 1 4457
spec 72 78 4414
subst 4462 4456 4451 4463 4460
subst 4453 4456 4454 4461 4464
subst 4453 4454 104 4455 4465
* 17 2951
= 4467 58
refl 2973
law 4469
subst 4468 2972 2134 3014 4470
spec 4384 1 4387
subst 4450 2973 4451 4471 4472
subst 4450 4451 104 4466 4473
refl 4363
law 4475
subst 4449 2971 104 4474 4476
subst 4367 4368 4334 4447 4477
* 201 8
+ 4364 4382
= 4479 4480
spec 4440 1 4441
spec 4481 2135 4482
subst 4361 4363 4334 4478 4483
refl 4358
law 4485
subst 4360 4352 4334 4484 4486
+ 1 4355
= 4356 4488
spec 41 103 267
refl 4353
law 4491
subst 4489 4351 103 4490 4492
subst 4357 4358 4335 4487 4493
* 201 2883
+ 4354 4382
= 4495 4496
spec 4440 39 4441
spec 4497 2136 4498
subst 4332 4353 4335 4494 4499
subst 4332 4335 4074 4350 4500
refl 4170
law 4502
subst 4331 4168 4074 4501 4503
subst 4174 4175 4077 4329 4504
* 3693 1
+ 4382 2772
= 4506 4507
* 1957 1
+ 4437 47
= 4509 4510
all 4511
spec 68 103 267
spec 4512 79 4513
spec 4508 2137 4514
subst 4071 4170 4077 4505 4515
subst 4071 4077 3895 4167 4516
refl 4068
law 4518
subst 4070 4062 3895 4517 4519
+ 1 4065
= 4066 4521
= 4064 1
+ 104 103
+ 52 4524
+ 5 4525
+ 202 201
+ 200 4527
+ 17 4528
= 4529 1
+ 5 4524
+ 52 4531
+ 17 4527
+ 200 4533
= 4534 317
spec 3974 103 3975
refl 4532
law 4537
subst 4535 4531 3890 4536 4538
+ 17 317
+ 200 25
= 4540 4541
spec 953 52 954
spec 4542 4524 4543
subst 4530 4532 3891 4539 4544
* 5 39
* 5 2136
+ 4546 4547
* 17 2144
+ 3155 4549
= 4550 1
+ 5 4547
+ 17 4549
= 4553 25
= 4549 1
* 5 2135
+ 47 4556
* 17 2143
+ 57 4558
= 4559 1
+ 52 4556
+ 200 4558
= 4562 317
= 4558 1
+ 4451 103
+ 4452 201
+ 1 201
= 4566 4567
refl 4565
law 4569
subst 4568 4451 104 4466 4570
* 17 2844
+ 4452 58
= 4572 4573
all 3204
spec 62 5 267
spec 4575 2134 4576
spec 4574 78 4577
subst 4564 4565 4524 4571 4578
refl 4561
law 4580
subst 4563 4556 4524 4579 4581
+ 1 4558
= 4559 4583
refl 4557
law 4585
subst 4584 47 52 4409 4586
subst 4560 4561 4525 4582 4587
spec 4575 1 4576
spec 60 2135 4589
subst 4555 4557 4525 4588 4590
refl 4552
law 4592
subst 4554 4547 4525 4591 4593
+ 1 4549
= 4550 4595
spec 41 5 267
refl 4548
law 4598
subst 4596 4546 5 4597 4599
subst 4551 4552 4526 4594 4600
* 17 2883
+ 3155 58
= 4602 4603
spec 4575 39 4576
spec 4604 2136 4605
subst 4523 4548 4526 4601 4606
subst 4523 4526 3891 4545 4607
refl 4063
law 4609
subst 4522 4061 3891 4608 4610
subst 4067 4068 3896 4520 4611
* 3694 1
+ 58 4506
= 4613 4614
* 1982 1
+ 2972 47
= 4616 4617
all 4618
spec 68 5 267
spec 4619 3689 4620
spec 4615 2137 4621
subst 3888 4063 3896 4612 4622
subst 3888 3896 3705 4060 4623
refl 3885
law 4625
subst 3887 3879 3705 4624 4626
+ 1 3882
= 3883 4628
= 3881 1
+ 100 94
+ 95 4631
+ 99 4632
+ 199 196
+ 197 4634
+ 198 4635
= 4636 1
+ 99 4631
+ 95 4638
+ 198 4634
+ 197 4640
= 4641 250
= 4640 1
+ 99 94
+ 100 4644
+ 198 196
+ 199 4646
= 4647 257
+ 1 198
= 695 4649
spec 15 99 267
spec 4650 94 4651
refl 4645
law 4653
subst 4648 4644 3698 4652 4654
+ 198 257
+ 199 695
= 4656 4657
spec 702 100 703
spec 4658 94 4659
subst 4643 4645 3699 4655 4660
refl 4639
law 4662
subst 4642 4638 3699 4661 4663
+ 198 250
+ 197 695
= 4665 4666
spec 702 95 703
spec 4667 4631 4668
subst 4637 4639 3700 4664 4669
* 99 39
* 99 2136
+ 4671 4672
* 198 39
* 198 2144
+ 4674 4675
= 4676 1
+ 99 4672
+ 198 4675
= 4679 695
= 4675 1
+ 95 94
+ 100 4682
+ 199 250
+ 197 257
= 4684 4685
spec 266 95 268
spec 4686 94 4687
* 99 1
* 99 2135
+ 4689 4690
* 198 5
* 198 2143
+ 4692 4693
= 4694 1
+ 100 4690
+ 199 4693
= 4697 257
= 4693 1
* 99 2134
+ 4700 4265
* 198 2142
* 198 79
+ 4702 4703
= 4704 1
+ 95 4265
+ 197 4703
= 4707 250
= 4703 1
subst 4709 4259 94 4264 4270
refl 4706
law 4711
subst 4708 4265 94 4710 4712
+ 1 4703
= 4704 4714
= 4702 1
* 1 4240
* 5 4243
= 4718 47
refl 4717
law 4720
subst 4719 4240 94 4286 4721
spec 4268 2134 4269
subst 4716 4717 95 4722 4723
refl 4701
law 4725
subst 4715 4700 95 4724 4726
subst 4705 4706 4682 4713 4727
* 198 2844
+ 4702 4266
= 4729 4730
* 260 8
* 260 5
* 260 1
+ 4733 4734
= 4732 4735
all 4736
spec 62 99 267
spec 4737 2134 4738
spec 4731 78 4739
subst 4699 4701 4682 4728 4740
refl 4696
law 4742
subst 4698 4690 4682 4741 4743
+ 1 4693
= 4694 4745
= 4692 1
* 1 2948
* 5 3019
= 4749 47
refl 4748
law 4751
subst 4750 2948 99 4274 4752
spec 4268 1 4269
subst 4747 4748 100 4753 4754
refl 4691
law 4756
subst 4746 4689 100 4755 4757
subst 4695 4696 4683 4744 4758
* 198 8
+ 4692 4266
= 4760 4761
spec 4737 1 4738
spec 4762 2135 4763
subst 4681 4691 4683 4759 4764
subst 4681 4683 4632 4688 4765
refl 4678
law 4767
subst 4680 4672 4632 4766 4768
+ 1 4675
= 4676 4770
spec 41 99 267
refl 4673
law 4773
subst 4771 4671 99 4772 4774
subst 4677 4678 4633 4769 4775
* 198 2883
+ 4674 4266
= 4777 4778
spec 4737 39 4738
spec 4779 2136 4780
subst 4630 4673 4633 4776 4781
subst 4630 4633 3700 4670 4782
refl 3880
law 4784
subst 4629 3878 3700 4783 4785
subst 3884 3885 3706 4627 4786
* 3695 1
+ 4266 4613
= 4788 4789
* 1997 1
+ 4734 47
= 4791 4792
all 4793
spec 68 99 267
spec 4794 3690 4795
spec 4790 2137 4796
subst 3697 3880 3706 4787 4797
subst 3697 3706 178 3877 4798
* 3691 149
* 3695 83
= 4801 4788
= 83 1
* 2883 3426
* 3429 3428
= 4805 1
+ 1 2134
+ 3426 4807
+ 5 2142
+ 3428 4809
= 4810 1
+ 78 4807
+ 39 4812
+ 79 4809
+ 39 4814
= 4815 2883
= 4814 1
+ 1 3450
+ 79 2142
+ 5 4819
= 4820 8
refl 4818
law 4822
subst 4821 3450 2135 3454 4823
+ 86 8
+ 5 1800
= 4825 4826
all 4827
spec 34 78 267
spec 4828 1 4829
spec 2437 2134 4830
subst 4817 4818 2136 4824 4831
refl 4813
law 4833
subst 4816 4812 2136 4832 4834
+ 3428 1
+ 39 2435
= 4836 4837
spec 3436 78 3437
spec 4838 4807 4839
subst 4811 4813 2137 4835 4840
* 39 3426
* 1 3426
+ 4842 4843
* 39 3428
* 5 3428
+ 4845 4846
= 4847 1
+ 3426 4843
+ 3428 4846
= 4850 4836
= 4846 1
+ 40 2134
+ 4546 2142
+ 1 2142
= 4854 4855
spec 41 1 267
refl 4853
law 4858
subst 4856 40 1 4857 4859
* 5 2883
+ 4546 47
= 4861 4862
spec 62 1 267
spec 61 39 4864
spec 4863 78 4865
subst 4852 4853 4807 4860 4866
refl 4849
law 4868
subst 4851 4843 4807 4867 4869
+ 1 4846
= 4847 4871
= 4845 1
* 39 78
+ 3489 4874
* 39 79
+ 3489 4876
= 4877 1
+ 39 4874
+ 39 4876
= 4880 2883
spec 44 78 267
refl 4879
law 4883
subst 4881 4874 78 4882 4884
+ 1 4876
= 4877 4886
refl 4875
law 4888
subst 4887 3489 39 3503 4889
subst 4878 4879 3426 4885 4890
spec 3508 78 3514
subst 4873 4875 3426 4891 4892
refl 4844
law 4894
subst 4872 4842 3426 4893 4895
subst 4848 4849 4808 4870 4896
spec 3527 1 3528
spec 3526 3426 4898
subst 4806 4844 4808 4897 4899
subst 4806 4808 2137 4841 4900
* 2883 146
* 3429 80
= 4903 3524
refl 4902
law 4905
subst 4904 146 3426 3587 4906
* 1 80
= 83 4908
refl 149
law 4910
subst 4909 144 2883 3559 4911
subst 4803 4902 4804 4907 4912
subst 4803 4804 2137 4901 4913
refl 4800
law 4915
subst 4802 149 2137 4914 4916
* 1 83
= 158 4918
= 157 1
+ 99 79
+ 4921 3889
+ 198 86
+ 4923 3897
= 4924 1
+ 79 3889
+ 99 4926
+ 86 3897
+ 198 4928
= 4929 695
= 4928 1
+ 79 103
+ 5 4932
+ 86 201
+ 17 4934
= 4935 25
spec 4198 103 4199
refl 4933
law 4938
subst 4936 4932 3689 4937 4939
+ 86 25
+ 17 1800
= 4941 4942
spec 1807 5 1808
spec 4943 103 4944
subst 4931 4933 3690 4940 4945
refl 4927
law 4947
subst 4930 4926 3690 4946 4948
+ 4923 1
= 4950 4205
spec 2000 79 2001
spec 4951 3889 4952
subst 4925 4927 3691 4949 4953
+ 4921 147
+ 4923 85
= 4956 4950
= 85 1
* 5 3426
* 17 3428
= 4960 1
+ 4546 103
+ 3155 201
= 4963 4567
refl 4962
law 4965
subst 4964 4546 5 4597 4966
spec 4604 78 4605
subst 4961 4962 3889 4967 4968
= 85 58
refl 147
law 4971
subst 4970 146 3426 3587 4972
subst 4958 4959 3889 4969 4973
refl 4955
law 4975
subst 4957 147 3889 4974 4976
+ 1 85
= 157 4978
= 87 1
* 86 3429
= 4981 1
+ 79 99
spec 4198 99 4199
+ 2758 3019
= 4985 1
+ 79 2948
+ 86 3019
= 4988 1800
refl 4987
law 4990
subst 4989 2948 99 4274 4991
+ 1 3019
= 4985 4993
refl 3472
law 4995
subst 4994 3455 79 4317 4996
subst 4986 4987 4983 4992 4997
spec 4322 1 4323
subst 4982 3472 4983 4998 4999
subst 4982 4983 4921 4984 5000
= 87 2772
refl 145
law 5003
subst 5002 144 2883 3559 5004
subst 4980 3471 4921 5001 5005
refl 148
law 5007
subst 4979 145 4921 5006 5008
subst 4920 4955 4922 4977 5009
subst 4920 4922 3691 4954 5010
refl 150
law 5012
subst 4919 148 3691 5011 5013
subst 3688 4800 3692 4917 5014
subst 3688 3692 178 4799 5015
refl 156
law 5017
subst 3687 150 178 5016 5018
subst 163 2127 194 3685 5019
subst 163 194 143 2126 5020
subst 162 156 143 5021 5018
+ 193 178
+ 243 220
= 5024 1
+ 95 141
+ 98 5026
+ 223 250
+ 197 255
= 5028 5029
+ 2353 1
+ 5 5031
= 2356 5032
all 5033
spec 34 98 267
spec 5034 95 5035
spec 5030 141 5036
+ 192 178
+ 98 5038
+ 242 220
+ 223 5040
= 5041 255
= 5040 1
+ 100 139
+ 95 5044
+ 102 5045
+ 200 305
+ 199 5047
+ 197 5048
+ 225 5049
= 5050 1
+ 102 5044
+ 95 5052
+ 225 5048
+ 197 5054
= 5055 250
+ 225 257
+ 199 315
= 5057 5058
spec 3306 100 3307
spec 5059 139 5060
refl 5053
law 5062
subst 5056 5052 141 5061 5063
+ 225 250
+ 197 315
= 5065 5066
spec 3306 95 3307
spec 5067 5044 5068
subst 5051 5053 5026 5064 5069
+ 191 178
+ 102 5071
+ 241 220
+ 225 5073
= 5074 315
= 5073 1
+ 107 134
+ 104 5077
+ 104 5078
+ 52 5079
+ 100 5080
+ 95 5081
+ 108 5082
+ 205 301
+ 202 5084
+ 202 5085
+ 200 5086
+ 199 5087
+ 197 5088
+ 103 5089
= 5090 1
+ 108 5081
+ 95 5092
+ 103 5088
+ 197 5094
= 5095 250
= 5094 1
+ 108 5080
+ 100 5098
+ 103 5087
+ 199 5100
= 5101 257
= 5100 1
+ 108 5079
+ 52 5104
+ 103 5086
+ 200 5106
= 5107 317
= 5106 1
+ 108 5078
+ 104 5110
+ 103 5085
+ 202 5112
= 5113 356
= 5112 1
+ 108 5077
+ 104 5116
+ 103 5084
+ 202 5118
= 5119 356
+ 103 420
+ 205 480
= 5121 5122
+ 5 1109
= 2568 5124
all 5125
spec 34 108 267
spec 5126 107 5127
spec 5123 134 5128
refl 5117
law 5130
subst 5120 5116 136 5129 5131
+ 103 356
+ 202 480
= 5133 5134
spec 5126 104 5127
spec 5135 5077 5136
subst 5115 5117 137 5132 5137
refl 5111
law 5139
subst 5114 5110 137 5138 5140
spec 5135 5078 5136
subst 5109 5111 138 5141 5142
refl 5105
law 5144
subst 5108 5104 138 5143 5145
+ 103 317
+ 200 480
= 5147 5148
spec 5126 52 5127
spec 5149 5079 5150
subst 5103 5105 139 5146 5151
refl 5099
law 5153
subst 5102 5098 139 5152 5154
+ 103 257
+ 199 480
= 5156 5157
spec 5126 100 5127
spec 5158 5080 5159
subst 5097 5099 5044 5155 5160
refl 5093
law 5162
subst 5096 5092 5044 5161 5163
+ 103 250
+ 197 480
= 5165 5166
spec 5126 95 5127
spec 5167 5081 5168
subst 5091 5093 5045 5164 5169
+ 190 178
+ 108 5171
+ 240 220
+ 103 5173
= 5174 480
= 5173 1
+ 107 133
+ 104 5177
+ 104 5178
+ 52 5179
+ 100 5180
+ 95 5181
+ 110 5182
+ 205 300
+ 202 5184
+ 202 5185
+ 200 5186
+ 199 5187
+ 197 5188
+ 226 5189
= 5190 1
+ 110 5181
+ 95 5192
+ 226 5188
+ 197 5194
= 5195 250
= 5194 1
+ 110 5180
+ 100 5198
+ 226 5187
+ 199 5200
= 5201 257
= 5200 1
+ 110 5179
+ 52 5204
+ 226 5186
+ 200 5206
= 5207 317
= 5206 1
+ 110 5178
+ 104 5210
+ 226 5185
+ 202 5212
= 5213 356
= 5212 1
+ 110 5177
+ 104 5216
+ 226 5184
+ 202 5218
= 5219 356
+ 226 420
+ 205 487
= 5221 5222
+ 2550 1
+ 5 5224
= 2553 5225
all 5226
spec 34 110 267
spec 5227 107 5228
spec 5223 133 5229
refl 5217
law 5231
subst 5220 5216 5077 5230 5232
+ 226 356
+ 202 487
= 5234 5235
spec 5227 104 5228
spec 5236 5177 5237
subst 5215 5217 5078 5233 5238
refl 5211
law 5240
subst 5214 5210 5078 5239 5241
spec 5236 5178 5237
subst 5209 5211 5079 5242 5243
refl 5205
law 5245
subst 5208 5204 5079 5244 5246
+ 226 317
+ 200 487
= 5248 5249
spec 5227 52 5228
spec 5250 5179 5251
subst 5203 5205 5080 5247 5252
refl 5199
law 5254
subst 5202 5198 5080 5253 5255
+ 226 257
+ 199 487
= 5257 5258
spec 5227 100 5228
spec 5259 5180 5260
subst 5197 5199 5081 5256 5261
refl 5193
law 5263
subst 5196 5192 5081 5262 5264
+ 226 250
+ 197 487
= 5266 5267
spec 5227 95 5228
spec 5268 5181 5269
subst 5191 5193 5082 5265 5270
+ 189 178
+ 110 5272
+ 239 220
+ 226 5274
= 5275 487
= 5274 1
+ 107 132
+ 104 5278
+ 104 5279
+ 52 5280
+ 100 5281
+ 95 5282
+ 110 5283
+ 205 299
+ 202 5285
+ 202 5286
+ 200 5287
+ 199 5288
+ 197 5289
+ 226 5290
= 5291 1
+ 110 5282
+ 95 5293
+ 226 5289
+ 197 5295
= 5296 250
= 5295 1
+ 110 5281
+ 100 5299
+ 226 5288
+ 199 5301
= 5302 257
= 5301 1
+ 110 5280
+ 52 5305
+ 226 5287
+ 200 5307
= 5308 317
= 5307 1
+ 110 5279
+ 104 5311
+ 226 5286
+ 202 5313
= 5314 356
= 5313 1
+ 110 5278
+ 104 5317
+ 226 5285
+ 202 5319
= 5320 356
spec 5223 132 5229
refl 5318
law 5323
subst 5321 5317 5177 5322 5324
spec 5236 5278 5237
subst 5316 5318 5178 5325 5326
refl 5312
law 5328
subst 5315 5311 5178 5327 5329
spec 5236 5279 5237
subst 5310 5312 5179 5330 5331
refl 5306
law 5333
subst 5309 5305 5179 5332 5334
spec 5250 5280 5251
subst 5304 5306 5180 5335 5336
refl 5300
law 5338
subst 5303 5299 5180 5337 5339
spec 5259 5281 5260
subst 5298 5300 5181 5340 5341
refl 5294
law 5343
subst 5297 5293 5181 5342 5344
spec 5268 5282 5269
subst 5292 5294 5182 5345 5346
+ 188 178
+ 110 5348
+ 238 220
+ 226 5350
= 5351 487
= 5350 1
+ 107 131
+ 104 5354
+ 104 5355
+ 52 5356
+ 100 5357
+ 95 5358
+ 112 5359
+ 205 298
+ 202 5361
+ 202 5362
+ 200 5363
+ 199 5364
+ 197 5365
+ 228 5366
= 5367 1
+ 112 5358
+ 95 5369
+ 228 5365
+ 197 5371
= 5372 250
= 5371 1
+ 112 5357
+ 100 5375
+ 228 5364
+ 199 5377
= 5378 257
= 5377 1
+ 112 5356
+ 52 5381
+ 228 5363
+ 200 5383
= 5384 317
= 5383 1
+ 112 5355
+ 104 5387
+ 228 5362
+ 202 5389
= 5390 356
= 5389 1
+ 112 5354
+ 104 5393
+ 228 5361
+ 202 5395
= 5396 356
+ 228 420
+ 205 495
= 5398 5399
+ 2682 1
+ 5 5401
= 2685 5402
all 5403
spec 34 112 267
spec 5404 107 5405
spec 5400 131 5406
refl 5394
law 5408
subst 5397 5393 5278 5407 5409
+ 228 356
+ 202 495
= 5411 5412
spec 5404 104 5405
spec 5413 5354 5414
subst 5392 5394 5279 5410 5415
refl 5388
law 5417
subst 5391 5387 5279 5416 5418
spec 5413 5355 5414
subst 5386 5388 5280 5419 5420
refl 5382
law 5422
subst 5385 5381 5280 5421 5423
+ 228 317
+ 200 495
= 5425 5426
spec 5404 52 5405
spec 5427 5356 5428
subst 5380 5382 5281 5424 5429
refl 5376
law 5431
subst 5379 5375 5281 5430 5432
+ 228 257
+ 199 495
= 5434 5435
spec 5404 100 5405
spec 5436 5357 5437
subst 5374 5376 5282 5433 5438
refl 5370
law 5440
subst 5373 5369 5282 5439 5441
+ 228 250
+ 197 495
= 5443 5444
spec 5404 95 5405
spec 5445 5358 5446
subst 5368 5370 5283 5442 5447
+ 187 178
+ 112 5449
+ 237 220
+ 228 5451
= 5452 495
= 5451 1
+ 94 128
+ 94 5455
+ 107 5456
+ 104 5457
+ 104 5458
+ 52 5459
+ 100 5460
+ 95 5461
+ 97 5462
+ 196 295
+ 196 5464
+ 205 5465
+ 202 5466
+ 202 5467
+ 200 5468
+ 199 5469
+ 197 5470
+ 222 5471
= 5472 1
+ 97 5461
+ 95 5474
+ 222 5470
+ 197 5476
= 5477 250
= 5476 1
+ 97 5460
+ 100 5480
+ 222 5469
+ 199 5482
= 5483 257
= 5482 1
+ 97 5459
+ 52 5486
+ 222 5468
+ 200 5488
= 5489 317
= 5488 1
+ 97 5458
+ 104 5492
+ 222 5467
+ 202 5494
= 5495 356
= 5494 1
+ 97 5457
+ 104 5498
+ 222 5466
+ 202 5500
= 5501 356
= 5500 1
+ 97 5456
+ 107 5504
+ 222 5465
+ 205 5506
= 5507 420
= 5506 1
+ 97 5455
+ 94 5510
+ 222 5464
+ 196 5512
= 5513 497
+ 222 497
+ 196 692
= 5515 5516
spec 2217 94 2218
spec 5517 128 5518
refl 5511
law 5520
subst 5514 5510 130 5519 5521
spec 5517 5455 5518
subst 5509 5511 131 5522 5523
refl 5505
law 5525
subst 5508 5504 131 5524 5526
+ 222 420
+ 205 692
= 5528 5529
spec 2217 107 2218
spec 5530 5456 5531
subst 5503 5505 5354 5527 5532
refl 5499
law 5534
subst 5502 5498 5354 5533 5535
+ 222 356
+ 202 692
= 5537 5538
spec 2217 104 2218
spec 5539 5457 5540
subst 5497 5499 5355 5536 5541
refl 5493
law 5543
subst 5496 5492 5355 5542 5544
spec 5539 5458 5540
subst 5491 5493 5356 5545 5546
refl 5487
law 5548
subst 5490 5486 5356 5547 5549
+ 222 317
+ 200 692
= 5551 5552
spec 2217 52 2218
spec 5553 5459 5554
subst 5485 5487 5357 5550 5555
refl 5481
law 5557
subst 5484 5480 5357 5556 5558
+ 222 257
+ 199 692
= 5560 5561
spec 2217 100 2218
spec 5562 5460 5563
subst 5479 5481 5358 5559 5564
refl 5475
law 5566
subst 5478 5474 5358 5565 5567
+ 222 250
+ 197 692
= 5569 5570
spec 2217 95 2218
spec 5571 5461 5572
subst 5473 5475 5359 5568 5573
+ 186 178
+ 97 5575
+ 236 220
+ 222 5577
= 5578 692
= 5577 1
+ 94 127
+ 94 5581
+ 107 5582
+ 104 5583
+ 104 5584
+ 52 5585
+ 100 5586
+ 95 5587
+ 97 5588
+ 196 294
+ 196 5590
+ 205 5591
+ 202 5592
+ 202 5593
+ 200 5594
+ 199 5595
+ 197 5596
+ 222 5597
= 5598 1
+ 97 5587
+ 95 5600
+ 222 5596
+ 197 5602
= 5603 250
= 5602 1
+ 97 5586
+ 100 5606
+ 222 5595
+ 199 5608
= 5609 257
= 5608 1
+ 97 5585
+ 52 5612
+ 222 5594
+ 200 5614
= 5615 317
= 5614 1
+ 97 5584
+ 104 5618
+ 222 5593
+ 202 5620
= 5621 356
= 5620 1
+ 97 5583
+ 104 5624
+ 222 5592
+ 202 5626
= 5627 356
= 5626 1
+ 97 5582
+ 107 5630
+ 222 5591
+ 205 5632
= 5633 420
= 5632 1
+ 97 5581
+ 94 5636
+ 222 5590
+ 196 5638
= 5639 497
spec 5517 127 5518
refl 5637
law 5642
subst 5640 5636 5455 5641 5643
spec 5517 5581 5518
subst 5635 5637 5456 5644 5645
refl 5631
law 5647
subst 5634 5630 5456 5646 5648
spec 5530 5582 5531
subst 5629 5631 5457 5649 5650
refl 5625
law 5652
subst 5628 5624 5457 5651 5653
spec 5539 5583 5540
subst 5623 5625 5458 5654 5655
refl 5619
law 5657
subst 5622 5618 5458 5656 5658
spec 5539 5584 5540
subst 5617 5619 5459 5659 5660
refl 5613
law 5662
subst 5616 5612 5459 5661 5663
spec 5553 5585 5554
subst 5611 5613 5460 5664 5665
refl 5607
law 5667
subst 5610 5606 5460 5666 5668
spec 5562 5586 5563
subst 5605 5607 5461 5669 5670
refl 5601
law 5672
subst 5604 5600 5461 5671 5673
spec 5571 5587 5572
subst 5599 5601 5462 5674 5675
+ 185 178
+ 97 5677
+ 235 220
+ 222 5679
= 5680 692
= 5679 1
+ 99 124
+ 99 5683
+ 94 5684
+ 94 5685
+ 107 5686
+ 104 5687
+ 104 5688
+ 52 5689
+ 100 5690
+ 95 5691
+ 101 5692
+ 198 291
+ 198 5694
+ 196 5695
+ 196 5696
+ 205 5697
+ 202 5698
+ 202 5699
+ 200 5700
+ 199 5701
+ 197 5702
+ 224 5703
= 5704 1
+ 101 5691
+ 95 5706
+ 224 5702
+ 197 5708
= 5709 250
= 5708 1
+ 101 5690
+ 100 5712
+ 224 5701
+ 199 5714
= 5715 257
= 5714 1
+ 101 5689
+ 52 5718
+ 224 5700
+ 200 5720
= 5721 317
= 5720 1
+ 101 5688
+ 104 5724
+ 224 5699
+ 202 5726
= 5727 356
= 5726 1
+ 101 5687
+ 104 5730
+ 224 5698
+ 202 5732
= 5733 356
= 5732 1
+ 101 5686
+ 107 5736
+ 224 5697
+ 205 5738
= 5739 420
= 5738 1
+ 101 5685
+ 94 5742
+ 224 5696
+ 196 5744
= 5745 497
= 5744 1
+ 101 5684
+ 94 5748
+ 224 5695
+ 196 5750
= 5751 497
= 5750 1
+ 101 5683
+ 99 5754
+ 224 5694
+ 198 5756
= 5757 695
+ 224 695
+ 198 944
= 5759 5760
spec 2281 99 2282
spec 5761 124 5762
refl 5755
law 5764
subst 5758 5754 126 5763 5765
spec 5761 5683 5762
subst 5753 5755 127 5766 5767
refl 5749
law 5769
subst 5752 5748 127 5768 5770
+ 224 497
+ 196 944
= 5772 5773
spec 2281 94 2282
spec 5774 5684 5775
subst 5747 5749 5581 5771 5776
refl 5743
law 5778
subst 5746 5742 5581 5777 5779
spec 5774 5685 5775
subst 5741 5743 5582 5780 5781
refl 5737
law 5783
subst 5740 5736 5582 5782 5784
+ 224 420
+ 205 944
= 5786 5787
spec 2281 107 2282
spec 5788 5686 5789
subst 5735 5737 5583 5785 5790
refl 5731
law 5792
subst 5734 5730 5583 5791 5793
+ 224 356
+ 202 944
= 5795 5796
spec 2281 104 2282
spec 5797 5687 5798
subst 5729 5731 5584 5794 5799
refl 5725
law 5801
subst 5728 5724 5584 5800 5802
spec 5797 5688 5798
subst 5723 5725 5585 5803 5804
refl 5719
law 5806
subst 5722 5718 5585 5805 5807
+ 224 317
+ 200 944
= 5809 5810
spec 2281 52 2282
spec 5811 5689 5812
subst 5717 5719 5586 5808 5813
refl 5713
law 5815
subst 5716 5712 5586 5814 5816
+ 224 257
+ 199 944
= 5818 5819
spec 2281 100 2282
spec 5820 5690 5821
subst 5711 5713 5587 5817 5822
refl 5707
law 5824
subst 5710 5706 5587 5823 5825
+ 224 250
+ 197 944
= 5827 5828
spec 2281 95 2282
spec 5829 5691 5830
subst 5705 5707 5588 5826 5831
+ 184 178
+ 101 5833
+ 234 220
+ 224 5835
= 5836 944
= 5835 1
+ 99 123
+ 99 5839
+ 94 5840
+ 94 5841
+ 107 5842
+ 104 5843
+ 104 5844
+ 52 5845
+ 100 5846
+ 95 5847
+ 101 5848
+ 198 290
+ 198 5850
+ 196 5851
+ 196 5852
+ 205 5853
+ 202 5854
+ 202 5855
+ 200 5856
+ 199 5857
+ 197 5858
+ 224 5859
= 5860 1
+ 101 5847
+ 95 5862
+ 224 5858
+ 197 5864
= 5865 250
= 5864 1
+ 101 5846
+ 100 5868
+ 224 5857
+ 199 5870
= 5871 257
= 5870 1
+ 101 5845
+ 52 5874
+ 224 5856
+ 200 5876
= 5877 317
= 5876 1
+ 101 5844
+ 104 5880
+ 224 5855
+ 202 5882
= 5883 356
= 5882 1
+ 101 5843
+ 104 5886
+ 224 5854
+ 202 5888
= 5889 356
= 5888 1
+ 101 5842
+ 107 5892
+ 224 5853
+ 205 5894
= 5895 420
= 5894 1
+ 101 5841
+ 94 5898
+ 224 5852
+ 196 5900
= 5901 497
= 5900 1
+ 101 5840
+ 94 5904
+ 224 5851
+ 196 5906
= 5907 497
= 5906 1
+ 101 5839
+ 99 5910
+ 224 5850
+ 198 5912
= 5913 695
spec 5761 123 5762
refl 5911
law 5916
subst 5914 5910 5683 5915 5917
spec 5761 5839 5762
subst 5909 5911 5684 5918 5919
refl 5905
law 5921
subst 5908 5904 5684 5920 5922
spec 5774 5840 5775
subst 5903 5905 5685 5923 5924
refl 5899
law 5926
subst 5902 5898 5685 5925 5927
spec 5774 5841 5775
subst 5897 5899 5686 5928 5929
refl 5893
law 5931
subst 5896 5892 5686 5930 5932
spec 5788 5842 5789
subst 5891 5893 5687 5933 5934
refl 5887
law 5936
subst 5890 5886 5687 5935 5937
spec 5797 5843 5798
subst 5885 5887 5688 5938 5939
refl 5881
law 5941
subst 5884 5880 5688 5940 5942
spec 5797 5844 5798
subst 5879 5881 5689 5943 5944
refl 5875
law 5946
subst 5878 5874 5689 5945 5947
spec 5811 5845 5812
subst 5873 5875 5690 5948 5949
refl 5869
law 5951
subst 5872 5868 5690 5950 5952
spec 5820 5846 5821
subst 5867 5869 5691 5953 5954
refl 5863
law 5956
subst 5866 5862 5691 5955 5957
spec 5829 5847 5830
subst 5861 5863 5692 5958 5959
+ 183 178
+ 101 5961
+ 233 220
+ 224 5963
= 5964 944
= 5963 1
+ 106 118
+ 103 5967
+ 103 5968
+ 5 5969
+ 99 5970
+ 99 5971
+ 94 5972
+ 94 5973
+ 107 5974
+ 104 5975
+ 104 5976
+ 52 5977
+ 100 5978
+ 95 5979
+ 17 5980
+ 204 285
+ 201 5982
+ 201 5983
+ 17 5984
+ 198 5985
+ 198 5986
+ 196 5987
+ 196 5988
+ 205 5989
+ 202 5990
+ 202 5991
+ 200 5992
+ 199 5993
+ 197 5994
+ 78 5995
= 5996 1
+ 17 5979
+ 95 5998
+ 78 5994
+ 197 6000
= 6001 250
= 6000 1
+ 17 5978
+ 100 6004
+ 78 5993
+ 199 6006
= 6007 257
= 6006 1
+ 17 5977
+ 52 6010
+ 78 5992
+ 200 6012
= 6013 317
= 6012 1
+ 17 5976
+ 104 6016
+ 78 5991
+ 202 6018
= 6019 356
= 6018 1
+ 17 5975
+ 104 6022
+ 78 5990
+ 202 6024
= 6025 356
= 6024 1
+ 17 5974
+ 107 6028
+ 78 5989
+ 205 6030
= 6031 420
= 6030 1
+ 17 5973
+ 94 6034
+ 78 5988
+ 196 6036
= 6037 497
= 6036 1
+ 17 5972
+ 94 6040
+ 78 5987
+ 196 6042
= 6043 497
= 6042 1
+ 17 5971
+ 99 6046
+ 78 5986
+ 198 6048
= 6049 695
= 6048 1
+ 17 5970
+ 99 6052
+ 78 5985
+ 198 6054
= 6055 695
= 6054 1
+ 17 5969
+ 5 6058
+ 78 5984
+ 17 6060
= 6061 25
= 6060 1
+ 17 5968
+ 103 6064
+ 78 5983
+ 201 6066
= 6067 1109
= 6066 1
+ 17 5967
+ 103 6070
+ 78 5982
+ 201 6072
= 6073 1109
+ 78 1400
+ 204 950
= 6075 6076
spec 2438 106 2439
spec 6077 118 6078
refl 6071
law 6080
subst 6074 6070 120 6079 6081
+ 78 1109
+ 201 950
= 6083 6084
spec 2438 103 2439
spec 6085 5967 6086
subst 6069 6071 121 6082 6087
refl 6065
law 6089
subst 6068 6064 121 6088 6090
spec 6085 5968 6086
subst 6063 6065 122 6091 6092
refl 6059
law 6094
subst 6062 6058 122 6093 6095
+ 78 25
+ 17 950
= 6097 6098
spec 2438 5 2439
spec 6099 5969 6100
subst 6057 6059 123 6096 6101
refl 6053
law 6103
subst 6056 6052 123 6102 6104
+ 78 695
+ 198 950
= 6106 6107
spec 2438 99 2439
spec 6108 5970 6109
subst 6051 6053 5839 6105 6110
refl 6047
law 6112
subst 6050 6046 5839 6111 6113
spec 6108 5971 6109
subst 6045 6047 5840 6114 6115
refl 6041
law 6117
subst 6044 6040 5840 6116 6118
+ 78 497
+ 196 950
= 6120 6121
spec 2438 94 2439
spec 6122 5972 6123
subst 6039 6041 5841 6119 6124
refl 6035
law 6126
subst 6038 6034 5841 6125 6127
spec 6122 5973 6123
subst 6033 6035 5842 6128 6129
refl 6029
law 6131
subst 6032 6028 5842 6130 6132
+ 78 420
+ 205 950
= 6134 6135
spec 2438 107 2439
spec 6136 5974 6137
subst 6027 6029 5843 6133 6138
refl 6023
law 6140
subst 6026 6022 5843 6139 6141
+ 78 356
+ 202 950
= 6143 6144
spec 2438 104 2439
spec 6145 5975 6146
subst 6021 6023 5844 6142 6147
refl 6017
law 6149
subst 6020 6016 5844 6148 6150
spec 6145 5976 6146
subst 6015 6017 5845 6151 6152
refl 6011
law 6154
subst 6014 6010 5845 6153 6155
+ 78 317
+ 200 950
= 6157 6158
spec 2438 52 2439
spec 6159 5977 6160
subst 6009 6011 5846 6156 6161
refl 6005
law 6163
subst 6008 6004 5846 6162 6164
+ 78 257
+ 199 950
= 6166 6167
spec 2438 100 2439
spec 6168 5978 6169
subst 6003 6005 5847 6165 6170
refl 5999
law 6172
subst 6002 5998 5847 6171 6173
+ 78 250
+ 197 950
= 6175 6176
spec 2438 95 2439
spec 6177 5979 6178
subst 5997 5999 5848 6174 6179
+ 182 178
+ 17 6181
+ 232 220
+ 78 6183
= 6184 950
= 6183 1
+ 106 117
+ 103 6187
+ 103 6188
+ 5 6189
+ 99 6190
+ 99 6191
+ 94 6192
+ 94 6193
+ 107 6194
+ 104 6195
+ 104 6196
+ 52 6197
+ 100 6198
+ 95 6199
+ 109 6200
+ 204 284
+ 201 6202
+ 201 6203
+ 17 6204
+ 198 6205
+ 198 6206
+ 196 6207
+ 196 6208
+ 205 6209
+ 202 6210
+ 202 6211
+ 200 6212
+ 199 6213
+ 197 6214
+ 93 6215
= 6216 1
+ 109 6199
+ 95 6218
+ 93 6214
+ 197 6220
= 6221 250
= 6220 1
+ 109 6198
+ 100 6224
+ 93 6213
+ 199 6226
= 6227 257
= 6226 1
+ 109 6197
+ 52 6230
+ 93 6212
+ 200 6232
= 6233 317
= 6232 1
+ 109 6196
+ 104 6236
+ 93 6211
+ 202 6238
= 6239 356
= 6238 1
+ 109 6195
+ 104 6242
+ 93 6210
+ 202 6244
= 6245 356
= 6244 1
+ 109 6194
+ 107 6248
+ 93 6209
+ 205 6250
= 6251 420
= 6250 1
+ 109 6193
+ 94 6254
+ 93 6208
+ 196 6256
= 6257 497
= 6256 1
+ 109 6192
+ 94 6260
+ 93 6207
+ 196 6262
= 6263 497
= 6262 1
+ 109 6191
+ 99 6266
+ 93 6206
+ 198 6268
= 6269 695
= 6268 1
+ 109 6190
+ 99 6272
+ 93 6205
+ 198 6274
= 6275 695
= 6274 1
+ 109 6189
+ 5 6278
+ 93 6204
+ 17 6280
= 6281 25
= 6280 1
+ 109 6188
+ 103 6284
+ 93 6203
+ 201 6286
= 6287 1109
= 6286 1
+ 109 6187
+ 103 6290
+ 93 6202
+ 201 6292
= 6293 1109
+ 93 1400
+ 204 1587
= 6295 6296
spec 2498 106 2499
spec 6297 117 6298
refl 6291
law 6300
subst 6294 6290 5967 6299 6301
+ 93 1109
+ 201 1587
= 6303 6304
spec 2498 103 2499
spec 6305 6187 6306
subst 6289 6291 5968 6302 6307
refl 6285
law 6309
subst 6288 6284 5968 6308 6310
spec 6305 6188 6306
subst 6283 6285 5969 6311 6312
refl 6279
law 6314
subst 6282 6278 5969 6313 6315
+ 93 25
+ 17 1587
= 6317 6318
spec 2498 5 2499
spec 6319 6189 6320
subst 6277 6279 5970 6316 6321
refl 6273
law 6323
subst 6276 6272 5970 6322 6324
+ 93 695
+ 198 1587
= 6326 6327
spec 2498 99 2499
spec 6328 6190 6329
subst 6271 6273 5971 6325 6330
refl 6267
law 6332
subst 6270 6266 5971 6331 6333
spec 6328 6191 6329
subst 6265 6267 5972 6334 6335
refl 6261
law 6337
subst 6264 6260 5972 6336 6338
+ 93 497
+ 196 1587
= 6340 6341
spec 2498 94 2499
spec 6342 6192 6343
subst 6259 6261 5973 6339 6344
refl 6255
law 6346
subst 6258 6254 5973 6345 6347
spec 6342 6193 6343
subst 6253 6255 5974 6348 6349
refl 6249
law 6351
subst 6252 6248 5974 6350 6352
+ 93 420
+ 205 1587
= 6354 6355
spec 2498 107 2499
spec 6356 6194 6357
subst 6247 6249 5975 6353 6358
refl 6243
law 6360
subst 6246 6242 5975 6359 6361
+ 93 356
+ 202 1587
= 6363 6364
spec 2498 104 2499
spec 6365 6195 6366
subst 6241 6243 5976 6362 6367
refl 6237
law 6369
subst 6240 6236 5976 6368 6370
spec 6365 6196 6366
subst 6235 6237 5977 6371 6372
refl 6231
law 6374
subst 6234 6230 5977 6373 6375
+ 93 317
+ 200 1587
= 6377 6378
spec 2498 52 2499
spec 6379 6197 6380
subst 6229 6231 5978 6376 6381
refl 6225
law 6383
subst 6228 6224 5978 6382 6384
+ 93 257
+ 199 1587
= 6386 6387
spec 2498 100 2499
spec 6388 6198 6389
subst 6223 6225 5979 6385 6390
refl 6219
law 6392
subst 6222 6218 5979 6391 6393
+ 93 250
+ 197 1587
= 6395 6396
spec 2498 95 2499
spec 6397 6199 6398
subst 6217 6219 5980 6394 6399
+ 181 178
+ 109 6401
+ 231 220
+ 93 6403
= 6404 1587
= 6403 1
+ 106 116
+ 103 6407
+ 103 6408
+ 5 6409
+ 99 6410
+ 99 6411
+ 94 6412
+ 94 6413
+ 107 6414
+ 104 6415
+ 104 6416
+ 52 6417
+ 100 6418
+ 95 6419
+ 109 6420
+ 204 283
+ 201 6422
+ 201 6423
+ 17 6424
+ 198 6425
+ 198 6426
+ 196 6427
+ 196 6428
+ 205 6429
+ 202 6430
+ 202 6431
+ 200 6432
+ 199 6433
+ 197 6434
+ 93 6435
= 6436 1
+ 109 6419
+ 95 6438
+ 93 6434
+ 197 6440
= 6441 250
= 6440 1
+ 109 6418
+ 100 6444
+ 93 6433
+ 199 6446
= 6447 257
= 6446 1
+ 109 6417
+ 52 6450
+ 93 6432
+ 200 6452
= 6453 317
= 6452 1
+ 109 6416
+ 104 6456
+ 93 6431
+ 202 6458
= 6459 356
= 6458 1
+ 109 6415
+ 104 6462
+ 93 6430
+ 202 6464
= 6465 356
= 6464 1
+ 109 6414
+ 107 6468
+ 93 6429
+ 205 6470
= 6471 420
= 6470 1
+ 109 6413
+ 94 6474
+ 93 6428
+ 196 6476
= 6477 497
= 6476 1
+ 109 6412
+ 94 6480
+ 93 6427
+ 196 6482
= 6483 497
= 6482 1
+ 109 6411
+ 99 6486
+ 93 6426
+ 198 6488
= 6489 695
= 6488 1
+ 109 6410
+ 99 6492
+ 93 6425
+ 198 6494
= 6495 695
= 6494 1
+ 109 6409
+ 5 6498
+ 93 6424
+ 17 6500
= 6501 25
= 6500 1
+ 109 6408
+ 103 6504
+ 93 6423
+ 201 6506
= 6507 1109
= 6506 1
+ 109 6407
+ 103 6510
+ 93 6422
+ 201 6512
= 6513 1109
spec 6297 116 6298
refl 6511
law 6516
subst 6514 6510 6187 6515 6517
spec 6305 6407 6306
subst 6509 6511 6188 6518 6519
refl 6505
law 6521
subst 6508 6504 6188 6520 6522
spec 6305 6408 6306
subst 6503 6505 6189 6523 6524
refl 6499
law 6526
subst 6502 6498 6189 6525 6527
spec 6319 6409 6320
subst 6497 6499 6190 6528 6529
refl 6493
law 6531
subst 6496 6492 6190 6530 6532
spec 6328 6410 6329
subst 6491 6493 6191 6533 6534
refl 6487
law 6536
subst 6490 6486 6191 6535 6537
spec 6328 6411 6329
subst 6485 6487 6192 6538 6539
refl 6481
law 6541
subst 6484 6480 6192 6540 6542
spec 6342 6412 6343
subst 6479 6481 6193 6543 6544
refl 6475
law 6546
subst 6478 6474 6193 6545 6547
spec 6342 6413 6343
subst 6473 6475 6194 6548 6549
refl 6469
law 6551
subst 6472 6468 6194 6550 6552
spec 6356 6414 6357
subst 6467 6469 6195 6553 6554
refl 6463
law 6556
subst 6466 6462 6195 6555 6557
spec 6365 6415 6366
subst 6461 6463 6196 6558 6559
refl 6457
law 6561
subst 6460 6456 6196 6560 6562
spec 6365 6416 6366
subst 6455 6457 6197 6563 6564
refl 6451
law 6566
subst 6454 6450 6197 6565 6567
spec 6379 6417 6380
subst 6449 6451 6198 6568 6569
refl 6445
law 6571
subst 6448 6444 6198 6570 6572
spec 6388 6418 6389
subst 6443 6445 6199 6573 6574
refl 6439
law 6576
subst 6442 6438 6199 6575 6577
spec 6397 6419 6398
subst 6437 6439 6200 6578 6579
+ 180 178
+ 109 6581
+ 230 220
+ 93 6583
= 6584 1587
= 6583 1
+ 106 115
+ 103 6587
+ 103 6588
+ 5 6589
+ 99 6590
+ 99 6591
+ 94 6592
+ 94 6593
+ 107 6594
+ 104 6595
+ 104 6596
+ 52 6597
+ 100 6598
+ 95 6599
+ 111 6600
+ 204 282
+ 201 6602
+ 201 6603
+ 17 6604
+ 198 6605
+ 198 6606
+ 196 6607
+ 196 6608
+ 205 6609
+ 202 6610
+ 202 6611
+ 200 6612
+ 199 6613
+ 197 6614
+ 227 6615
= 6616 1
+ 111 6599
+ 95 6618
+ 227 6614
+ 197 6620
= 6621 250
= 6620 1
+ 111 6598
+ 100 6624
+ 227 6613
+ 199 6626
= 6627 257
= 6626 1
+ 111 6597
+ 52 6630
+ 227 6612
+ 200 6632
= 6633 317
= 6632 1
+ 111 6596
+ 104 6636
+ 227 6611
+ 202 6638
= 6639 356
= 6638 1
+ 111 6595
+ 104 6642
+ 227 6610
+ 202 6644
= 6645 356
= 6644 1
+ 111 6594
+ 107 6648
+ 227 6609
+ 205 6650
= 6651 420
= 6650 1
+ 111 6593
+ 94 6654
+ 227 6608
+ 196 6656
= 6657 497
= 6656 1
+ 111 6592
+ 94 6660
+ 227 6607
+ 196 6662
= 6663 497
= 6662 1
+ 111 6591
+ 99 6666
+ 227 6606
+ 198 6668
= 6669 695
= 6668 1
+ 111 6590
+ 99 6672
+ 227 6605
+ 198 6674
= 6675 695
= 6674 1
+ 111 6589
+ 5 6678
+ 227 6604
+ 17 6680
= 6681 25
= 6680 1
+ 111 6588
+ 103 6684
+ 227 6603
+ 201 6686
= 6687 1109
= 6686 1
+ 111 6587
+ 103 6690
+ 227 6602
+ 201 6692
= 6693 1109
+ 227 1400
+ 204 1595
= 6695 6696
spec 2648 106 2649
spec 6697 115 6698
refl 6691
law 6700
subst 6694 6690 6407 6699 6701
+ 227 1109
+ 201 1595
= 6703 6704
spec 2648 103 2649
spec 6705 6587 6706
subst 6689 6691 6408 6702 6707
refl 6685
law 6709
subst 6688 6684 6408 6708 6710
spec 6705 6588 6706
subst 6683 6685 6409 6711 6712
refl 6679
law 6714
subst 6682 6678 6409 6713 6715
+ 227 25
+ 17 1595
= 6717 6718
spec 2648 5 2649
spec 6719 6589 6720
subst 6677 6679 6410 6716 6721
refl 6673
law 6723
subst 6676 6672 6410 6722 6724
+ 227 695
+ 198 1595
= 6726 6727
spec 2648 99 2649
spec 6728 6590 6729
subst 6671 6673 6411 6725 6730
refl 6667
law 6732
subst 6670 6666 6411 6731 6733
spec 6728 6591 6729
subst 6665 6667 6412 6734 6735
refl 6661
law 6737
subst 6664 6660 6412 6736 6738
+ 227 497
+ 196 1595
= 6740 6741
spec 2648 94 2649
spec 6742 6592 6743
subst 6659 6661 6413 6739 6744
refl 6655
law 6746
subst 6658 6654 6413 6745 6747
spec 6742 6593 6743
subst 6653 6655 6414 6748 6749
refl 6649
law 6751
subst 6652 6648 6414 6750 6752
+ 227 420
+ 205 1595
= 6754 6755
spec 2648 107 2649
spec 6756 6594 6757
subst 6647 6649 6415 6753 6758
refl 6643
law 6760
subst 6646 6642 6415 6759 6761
+ 227 356
+ 202 1595
= 6763 6764
spec 2648 104 2649
spec 6765 6595 6766
subst 6641 6643 6416 6762 6767
refl 6637
law 6769
subst 6640 6636 6416 6768 6770
spec 6765 6596 6766
subst 6635 6637 6417 6771 6772
refl 6631
law 6774
subst 6634 6630 6417 6773 6775
+ 227 317
+ 200 1595
= 6777 6778
spec 2648 52 2649
spec 6779 6597 6780
subst 6629 6631 6418 6776 6781
refl 6625
law 6783
subst 6628 6624 6418 6782 6784
+ 227 257
+ 199 1595
= 6786 6787
spec 2648 100 2649
spec 6788 6598 6789
subst 6623 6625 6419 6785 6790
refl 6619
law 6792
subst 6622 6618 6419 6791 6793
+ 227 250
+ 197 1595
= 6795 6796
spec 2648 95 2649
spec 6797 6599 6798
subst 6617 6619 6420 6794 6799
+ 179 178
+ 111 6801
+ 229 220
+ 227 6803
= 6804 1595
= 6803 1
+ 93 113
+ 106 6807
+ 103 6808
+ 103 6809
+ 5 6810
+ 99 6811
+ 99 6812
+ 94 6813
+ 94 6814
+ 107 6815
+ 104 6816
+ 104 6817
+ 52 6818
+ 100 6819
+ 95 6820
+ 96 6821
+ 195 280
+ 204 6823
+ 201 6824
+ 201 6825
+ 17 6826
+ 198 6827
+ 198 6828
+ 196 6829
+ 196 6830
+ 205 6831
+ 202 6832
+ 202 6833
+ 200 6834
+ 199 6835
+ 197 6836
+ 221 6837
= 6838 1
+ 96 6820
+ 95 6840
+ 221 6836
+ 197 6842
= 6843 250
= 6842 1
+ 96 6819
+ 100 6846
+ 221 6835
+ 199 6848
= 6849 257
= 6848 1
+ 96 6818
+ 52 6852
+ 221 6834
+ 200 6854
= 6855 317
= 6854 1
+ 96 6817
+ 104 6858
+ 221 6833
+ 202 6860
= 6861 356
= 6860 1
+ 96 6816
+ 104 6864
+ 221 6832
+ 202 6866
= 6867 356
= 6866 1
+ 96 6815
+ 107 6870
+ 221 6831
+ 205 6872
= 6873 420
= 6872 1
+ 96 6814
+ 94 6876
+ 221 6830
+ 196 6878
= 6879 497
= 6878 1
+ 96 6813
+ 94 6882
+ 221 6829
+ 196 6884
= 6885 497
= 6884 1
+ 96 6812
+ 99 6888
+ 221 6828
+ 198 6890
= 6891 695
= 6890 1
+ 96 6811
+ 99 6894
+ 221 6827
+ 198 6896
= 6897 695
= 6896 1
+ 96 6810
+ 5 6900
+ 221 6826
+ 17 6902
= 6903 25
= 6902 1
+ 96 6809
+ 103 6906
+ 221 6825
+ 201 6908
= 6909 1109
= 6908 1
+ 96 6808
+ 103 6912
+ 221 6824
+ 201 6914
= 6915 1109
= 6914 1
+ 96 6807
+ 106 6918
+ 221 6823
+ 204 6920
= 6921 1400
+ 221 1597
+ 195 1798
= 6923 6924
+ 2211 8
+ 2211 1
+ 5 6927
= 6926 6928
all 6929
spec 34 96 267
spec 6930 93 6931
spec 6925 113 6932
refl 6919
law 6934
subst 6922 6918 115 6933 6935
+ 221 1400
+ 204 1798
= 6937 6938
spec 6930 106 6931
spec 6939 6807 6940
subst 6917 6919 6587 6936 6941
refl 6913
law 6943
subst 6916 6912 6587 6942 6944
+ 221 1109
+ 201 1798
= 6946 6947
spec 6930 103 6931
spec 6948 6808 6949
subst 6911 6913 6588 6945 6950
refl 6907
law 6952
subst 6910 6906 6588 6951 6953
spec 6948 6809 6949
subst 6905 6907 6589 6954 6955
refl 6901
law 6957
subst 6904 6900 6589 6956 6958
+ 221 25
+ 17 1798
= 6960 6961
spec 6930 5 6931
spec 6962 6810 6963
subst 6899 6901 6590 6959 6964
refl 6895
law 6966
subst 6898 6894 6590 6965 6967
+ 221 695
+ 198 1798
= 6969 6970
spec 6930 99 6931
spec 6971 6811 6972
subst 6893 6895 6591 6968 6973
refl 6889
law 6975
subst 6892 6888 6591 6974 6976
spec 6971 6812 6972
subst 6887 6889 6592 6977 6978
refl 6883
law 6980
subst 6886 6882 6592 6979 6981
+ 221 497
+ 196 1798
= 6983 6984
spec 6930 94 6931
spec 6985 6813 6986
subst 6881 6883 6593 6982 6987
refl 6877
law 6989
subst 6880 6876 6593 6988 6990
spec 6985 6814 6986
subst 6875 6877 6594 6991 6992
refl 6871
law 6994
subst 6874 6870 6594 6993 6995
+ 221 420
+ 205 1798
= 6997 6998
spec 6930 107 6931
spec 6999 6815 7000
subst 6869 6871 6595 6996 7001
refl 6865
law 7003
subst 6868 6864 6595 7002 7004
+ 221 356
+ 202 1798
= 7006 7007
spec 6930 104 6931
spec 7008 6816 7009
subst 6863 6865 6596 7005 7010
refl 6859
law 7012
subst 6862 6858 6596 7011 7013
spec 7008 6817 7009
subst 6857 6859 6597 7014 7015
refl 6853
law 7017
subst 6856 6852 6597 7016 7018
+ 221 317
+ 200 1798
= 7020 7021
spec 6930 52 6931
spec 7022 6818 7023
subst 6851 6853 6598 7019 7024
refl 6847
law 7026
subst 6850 6846 6598 7025 7027
+ 221 257
+ 199 1798
= 7029 7030
spec 6930 100 6931
spec 7031 6819 7032
subst 6845 6847 6599 7028 7033
refl 6841
law 7035
subst 6844 6840 6599 7034 7036
+ 221 250
+ 197 1798
= 7038 7039
spec 6930 95 6931
spec 7040 6820 7041
subst 6839 6841 6600 7037 7042
+ 86 178
+ 96 7044
+ 76 220
+ 221 7046
= 7047 1798
= 7046 1
+ 86 177
+ 95 7050
+ 76 219
+ 197 7052
= 7053 250
= 7052 1
+ 86 176
+ 100 7056
+ 76 218
+ 199 7058
= 7059 257
= 7058 1
+ 86 175
+ 52 7062
+ 76 217
+ 200 7064
= 7065 317
= 7064 1
+ 86 174
+ 104 7068
+ 76 216
+ 202 7070
= 7071 356
= 7070 1
+ 86 173
+ 104 7074
+ 76 215
+ 202 7076
= 7077 356
= 7076 1
+ 86 172
+ 107 7080
+ 76 214
+ 205 7082
= 7083 420
= 7082 1
+ 86 171
+ 94 7086
+ 76 213
+ 196 7088
= 7089 497
= 7088 1
+ 86 170
+ 94 7092
+ 76 212
+ 196 7094
= 7095 497
= 7094 1
+ 86 169
+ 99 7098
+ 76 211
+ 198 7100
= 7101 695
= 7100 1
+ 86 168
+ 99 7104
+ 76 210
+ 198 7106
= 7107 695
= 7106 1
+ 86 167
+ 5 7110
+ 76 209
+ 17 7112
= 7113 25
= 7112 1
+ 86 166
+ 103 7116
+ 76 208
+ 201 7118
= 7119 1109
= 7118 1
+ 86 165
+ 103 7122
+ 76 207
+ 201 7124
= 7125 1109
= 7124 1
+ 86 164
+ 106 7128
+ 76 206
+ 204 7130
= 7131 1400
= 7130 1
+ 86 79
+ 93 7134
+ 76 86
+ 195 7136
= 7137 1597
spec 2731 79 2732
refl 7135
law 7140
subst 7138 7134 113 7139 7141
+ 76 1597
+ 195 1804
= 7143 7144
spec 2744 93 2745
spec 7145 79 7146
subst 7133 7135 6807 7142 7147
refl 7129
law 7149
subst 7132 7128 6807 7148 7150
+ 76 1400
+ 204 1804
= 7152 7153
spec 2744 106 2745
spec 7154 164 7155
subst 7127 7129 6808 7151 7156
refl 7123
law 7158
subst 7126 7122 6808 7157 7159
+ 76 1109
+ 201 1804
= 7161 7162
spec 2744 103 2745
spec 7163 165 7164
subst 7121 7123 6809 7160 7165
refl 7117
law 7167
subst 7120 7116 6809 7166 7168
spec 7163 166 7164
subst 7115 7117 6810 7169 7170
refl 7111
law 7172
subst 7114 7110 6810 7171 7173
+ 76 25
+ 17 1804
= 7175 7176
spec 2744 5 2745
spec 7177 167 7178
subst 7109 7111 6811 7174 7179
refl 7105
law 7181
subst 7108 7104 6811 7180 7182
+ 76 695
+ 198 1804
= 7184 7185
spec 2744 99 2745
spec 7186 168 7187
subst 7103 7105 6812 7183 7188
refl 7099
law 7190
subst 7102 7098 6812 7189 7191
spec 7186 169 7187
subst 7097 7099 6813 7192 7193
refl 7093
law 7195
subst 7096 7092 6813 7194 7196
+ 76 497
+ 196 1804
= 7198 7199
spec 2744 94 2745
spec 7200 170 7201
subst 7091 7093 6814 7197 7202
refl 7087
law 7204
subst 7090 7086 6814 7203 7205
spec 7200 171 7201
subst 7085 7087 6815 7206 7207
refl 7081
law 7209
subst 7084 7080 6815 7208 7210
+ 76 420
+ 205 1804
= 7212 7213
spec 2744 107 2745
spec 7214 172 7215
subst 7079 7081 6816 7211 7216
refl 7075
law 7218
subst 7078 7074 6816 7217 7219
+ 76 356
+ 202 1804
= 7221 7222
spec 2744 104 2745
spec 7223 173 7224
subst 7073 7075 6817 7220 7225
refl 7069
law 7227
subst 7072 7068 6817 7226 7228
spec 7223 174 7224
subst 7067 7069 6818 7229 7230
refl 7063
law 7232
subst 7066 7062 6818 7231 7233
+ 76 317
+ 200 1804
= 7235 7236
spec 2744 52 2745
spec 7237 175 7238
subst 7061 7063 6819 7234 7239
refl 7057
law 7241
subst 7060 7056 6819 7240 7242
+ 76 257
+ 199 1804
= 7244 7245
spec 2744 100 2745
spec 7246 176 7247
subst 7055 7057 6820 7243 7248
refl 7051
law 7250
subst 7054 7050 6820 7249 7251
+ 76 250
+ 197 1804
= 7253 7254
spec 2744 95 2745
spec 7255 177 7256
subst 7049 7051 6821 7252 7257
refl 7045
law 7259
subst 7048 7044 6821 7258 7260
+ 229 1
+ 221 1804
= 7262 7263
+ 2211 5
+ 7265 1
= 7266 6926
all 7267
spec 23 96 267
spec 7268 86 7269
spec 7264 178 7270
subst 6806 7045 6822 7261 7271
subst 6806 6822 6600 7043 7272
refl 6802
law 7274
subst 6805 6801 6600 7273 7275
+ 230 1
+ 227 7262
= 7277 7278
+ 2643 5
+ 7280 1
= 7281 2644
all 7282
spec 23 111 267
spec 7283 179 7284
spec 7279 178 7285
subst 6586 6802 6601 7276 7286
subst 6586 6601 6420 6800 7287
refl 6582
law 7289
subst 6585 6581 6420 7288 7290
+ 231 1
+ 93 7277
= 7292 7293
spec 2670 180 2671
spec 7294 178 7295
subst 6406 6582 6421 7291 7296
subst 6406 6421 6200 6580 7297
refl 6402
law 7299
subst 6405 6401 6200 7298 7300
+ 232 1
+ 93 7292
= 7302 7303
spec 2670 181 2671
spec 7304 178 7305
subst 6186 6402 6201 7301 7306
subst 6186 6201 5980 6400 7307
refl 6182
law 7309
subst 6185 6181 5980 7308 7310
+ 233 1
+ 78 7302
= 7312 7313
spec 2538 182 2539
spec 7314 178 7315
subst 5966 6182 5981 7311 7316
subst 5966 5981 5848 6180 7317
refl 5962
law 7319
subst 5965 5961 5848 7318 7320
+ 234 1
+ 224 7312
= 7322 7323
+ 3412 1
= 7325 2277
all 7326
spec 23 101 267
spec 7327 183 7328
spec 7324 178 7329
subst 5838 5962 5849 7321 7330
subst 5838 5849 5692 5960 7331
refl 5834
law 7333
subst 5837 5833 5692 7332 7334
+ 235 1
+ 224 7322
= 7336 7337
spec 7327 184 7328
spec 7338 178 7339
subst 5682 5834 5693 7335 7340
subst 5682 5693 5588 5832 7341
refl 5678
law 7343
subst 5681 5677 5588 7342 7344
+ 236 1
+ 222 7336
= 7346 7347
spec 2325 185 2326
spec 7348 178 7349
subst 5580 5678 5589 7345 7350
subst 5580 5589 5462 5676 7351
refl 5576
law 7353
subst 5579 5575 5462 7352 7354
+ 237 1
+ 222 7346
= 7356 7357
spec 2325 186 2326
spec 7358 178 7359
subst 5454 5576 5463 7355 7360
subst 5454 5463 5359 5574 7361
refl 5450
law 7363
subst 5453 5449 5359 7362 7364
+ 238 1
+ 228 7356
= 7366 7367
spec 2687 187 2688
spec 7368 178 7369
subst 5353 5450 5360 7365 7370
subst 5353 5360 5283 5448 7371
refl 5349
law 7373
subst 5352 5348 5283 7372 7374
+ 239 1
+ 226 7366
= 7376 7377
spec 2555 188 2556
spec 7378 178 7379
subst 5277 5349 5284 7375 7380
subst 5277 5284 5182 5347 7381
refl 5273
law 7383
subst 5276 5272 5182 7382 7384
+ 240 1
+ 226 7376
= 7386 7387
spec 2555 189 2556
spec 7388 178 7389
subst 5176 5273 5183 7385 7390
subst 5176 5183 5082 5271 7391
refl 5172
law 7393
subst 5175 5171 5082 7392 7394
+ 241 1
+ 103 7386
= 7396 7397
spec 2570 190 2571
spec 7398 178 7399
subst 5076 5172 5083 7395 7400
subst 5076 5083 5045 5170 7401
refl 5072
law 7403
subst 5075 5071 5045 7402 7404
+ 242 1
+ 225 7396
= 7406 7407
spec 2342 191 2343
spec 7408 178 7409
subst 5043 5072 5046 7405 7410
subst 5043 5046 5026 5070 7411
refl 5039
law 7413
subst 5042 5038 5026 7412 7414
+ 243 1
+ 223 7406
= 7416 7417
spec 2358 192 2359
spec 7418 178 7419
subst 5025 5039 5027 7415 7420
subst 5025 5027 143 5037 7421
+ 147 145
* 7423 154
+ 193 7424
+ 243 90
= 7426 7416
= 90 1
* 3691 154
* 3695 89
= 7430 4788
refl 7429
law 7432
subst 7431 154 2137 3592 7433
= 90 3596
= 88 1
+ 3889 4921
+ 3897 4923
= 7438 1
+ 99 3689
+ 5 7440
spec 3948 3689 3949
+ 103 4921
+ 5 7443
+ 201 4923
+ 17 7445
= 7446 25
spec 4003 79 4004
refl 7444
law 7449
subst 7447 7443 7440 7448 7450
spec 4038 4921 4039
subst 7439 7444 7441 7451 7452
subst 7439 7441 3691 7442 7453
+ 3889 145
+ 3897 87
= 7456 4036
refl 7455
law 7458
subst 7457 145 4921 5006 7459
+ 1 87
= 88 7461
refl 7423
law 7463
subst 7462 147 3889 4974 7464
subst 7436 7455 7437 7460 7465
subst 7436 7437 3691 7454 7466
refl 7424
law 7468
subst 7435 7423 3691 7467 7469
subst 7428 7429 3692 7434 7470
subst 7428 3692 178 4799 7471
refl 7425
law 7473
subst 7427 7424 178 7472 7474
+ 1 90
= 91 7476
+ 152 151
* 7478 149
= 84 1
* 2133 149
* 2141 83
= 7482 3409
refl 7481
law 7484
subst 7483 149 2137 4914 7485
= 84 4918
= 82 1
+ 3599 2374
+ 3601 2382
= 7490 1
+ 86 2374
+ 101 7492
+ 76 2382
+ 224 7494
= 7495 944
= 7494 1
+ 86 109
+ 17 7498
+ 76 93
+ 78 7500
= 7501 950
spec 2731 109 2732
refl 7499
law 7504
subst 7502 7498 2131 7503 7505
+ 76 950
+ 78 1804
= 7507 7508
spec 2744 17 2745
spec 7509 109 7510
subst 7497 7499 2132 7506 7511
refl 7493
law 7513
subst 7496 7492 2132 7512 7514
+ 3601 1
= 7516 2738
spec 7327 86 7328
spec 7517 2374 7518
subst 7491 7493 2133 7515 7519
+ 3599 151
+ 3601 81
= 7522 7516
refl 7521
law 7524
subst 7523 151 2374 3672 7525
+ 1 81
= 82 7527
refl 7478
law 7529
subst 7528 152 3599 3650 7530
subst 7488 7521 7489 7526 7531
subst 7488 7489 2133 7520 7532
refl 7479
law 7534
subst 7487 7478 2133 7533 7535
subst 7480 7481 2138 7486 7536
subst 7480 2138 193 3421 7537
+ 7479 7424
refl 7539
law 7540
subst 7477 7479 193 7538 7541
subst 92 7425 5023 7475 7542
subst 92 5023 143 7422 7543
subst 92 143 156 5022 7544
gen 7545
gen 7546
gen 7547
gen 7548
gen 7549
gen 7550
intro 7551
* 57 144
* 5 144
* 17 7554
= 7553 7555
imp 72 7556
all 7557
* 47 0
* 1 0
* 5 7560
= 7559 7561
ind 72
* 57 0
= 7564 1
= 0 1
* 5 0
* 17 0
= 7568 58
= 1 7567
mul0 1
law 7571
refl 7560
law 7573
subst 7570 7560 0 7572 7574
refl 7567
law 7576
subst 7569 0 7560 7575 7577
= 1 7568
mul0 5
law 7580
subst 7579 7567 0 7581 7577
subst 7566 7567 7561 7578 7582
mul0 47
law 7584
subst 7565 0 7561 7583 7585
mp 7562 7563 7586
* 78 17
* 7588 6
= 7589 1
+ 70 57
* 7588 5
+ 7592 7588
= 7593 1
+ 71 57
* 78 57
+ 7596 7588
= 7597 1
+ 47 5
* 17 7599
+ 57 17
* 78 7601
= 7602 2972
* 17 6
= 1 7604
mulS 5 1
law 7606
refl 7554
law 7608
subst 7605 7554 7599 7607 7609
refl 7600
law 7611
subst 7603 7599 7554 7610 7612
= 1 7602
+ 57 1
* 78 7615
+ 7596 2972
= 7616 7617
spec 3188 47 3189
spec 7618 5 7619
subst 7614 7600 7595 7620 7612
subst 7598 7600 7555 7613 7621
+ 1 7588
= 7593 7623
refl 7591
law 7625
subst 7624 70 71 267 7626
subst 7594 7595 7555 7622 7627
mulS 57 1
law 7629
subst 7590 7591 7555 7628 7630
intro 7631
gen 7632
mp 7558 7587 7633
gen 7634
gen 7635
mp 75 7552 7636
intro 7637
+ 78 17
* 7639 5
= 7640 1
* 1 18
* 5 7639
= 7643 1
+ 108 52
+ 103 200
= 7646 1
+ 58 52
+ 2978 200
+ 2978 1
= 7649 7650
spec 54 1 267
spec 53 5 7652
refl 7648
law 7654
subst 7651 52 47 7653 7655
+ 1 200
= 7646 7657
spec 53 17 7652
refl 7645
law 7660
subst 7658 108 58 7659 7661
subst 7647 7648 65 7656 7662
* 5 950
+ 103 47
= 7664 7665
spec 61 17 4864
spec 7666 5 7667
subst 7644 7645 65 7663 7668
* 7639 1
* 1 7639
= 7670 7671
spec 54 18 267
spec 7672 1 7673
subst 7641 7642 65 7669 7674
gen 7675
gen 7676
gen 7677
mp 69 7638 7678
intro 7679
+ 5 144
* 17 7681
* 17 144
+ 57 7683
= 7682 7684
imp 60 7685
all 7686
* 5 3543
+ 47 7567
= 7688 7689
ind 60
* 17 3545
= 7692 1
= 57 1
+ 47 0
+ 57 0
= 7696 7615
refl 7695
law 7698
subst 7697 0 7567 7582 7699
= 1 7696
add0 47
law 7702
subst 7701 7695 47 7703 7699
subst 7694 7695 7689 7700 7704
= 7692 58
refl 7688
law 7707
subst 7706 3543 1 3549 7708
subst 7693 47 7689 7705 7709
mp 7690 7691 7710
+ 17 6
* 78 7712
= 7713 1
* 17 9
s 18
* 78 7716
= 7717 1
+ 56 17
* 78 18
+ 7720 78
= 7721 1
+ 59 17
+ 7588 2978
+ 7724 78
= 7725 1
+ 58 17
+ 57 7727
+ 2978 78
+ 7588 7729
+ 7588 1
= 7730 7731
* 78 6
= 1 7733
mulS 17 1
law 7735
refl 7683
law 7737
subst 7734 7683 7727 7736 7738
refl 7728
law 7740
subst 7732 7727 7683 7739 7741
+ 7724 1
+ 7588 7650
= 7743 7744
+ 4241 5
+ 7746 1
+ 4241 8
= 7747 7748
all 7749
spec 23 57 267
spec 7750 58 7751
spec 7745 17 7752
subst 7726 7728 7684 7742 7753
+ 1 78
= 7721 7755
refl 7719
law 7757
subst 7756 56 59 267 7758
subst 7722 7723 7684 7754 7759
mulS 17 8
law 7761
subst 7718 7719 7684 7760 7762
= 7713 2972
addS 5 1
law 7765
refl 7682
law 7767
subst 7764 7681 9 7766 7768
subst 7714 7715 7684 7763 7769
intro 7770
gen 7771
mp 7687 7711 7772
gen 7773
gen 7774
mp 63 7680 7775
intro 7776
* 144 5
= 7554 7778
imp 53 7779
all 7780
= 7560 36
ind 53
= 7567 1
* 0 5
= 1 7785
spec 37 1 267
refl 36
law 7788
subst 7786 36 0 7787 7789
subst 7784 0 36 7790 7572
mp 7782 7783 7791
= 7604 1
= 7601 1
+ 52 5
* 6 17
= 1 7796
spec 50 1 267
spec 49 5 7798
refl 7778
law 7800
subst 7797 7778 7795 7799 7801
+ 1 17
= 7601 7803
refl 7599
law 7805
subst 7804 47 52 267 7806
subst 7794 7795 7778 7802 7807
subst 7793 7599 7778 7808 7607
intro 7809
gen 7810
mp 7781 7792 7811
gen 7812
mp 55 7777 7813
intro 7814
* 6 144
+ 7554 144
= 7816 7817
imp 49 7818
all 7819
* 144 0
+ 7560 0
= 7821 7822
ind 49
* 6 0
= 7825 1
+ 7567 0
= 1 7827
add0 7560
law 7829
refl 7822
law 7831
subst 7828 7822 7560 7830 7832
subst 7566 7560 7822 7833 7575
mul0 144
law 7835
subst 7826 0 7822 7834 7836
mp 7823 7824 7837
s 17
* 7839 6
= 7840 1
+ 46 6
* 7839 5
+ 7843 7839
= 7844 1
+ 48 6
+ 57 5
+ 7847 7839
= 7848 1
+ 48 5
s 7850
+ 7847 17
s 7852
= 7853 1
+ 7599 1
s 7855
+ 7601 5
s 7857
= 7858 1
+ 7599 144
+ 7601 6
+ 1 6
= 7861 7862
refl 7860
law 7864
subst 7863 7599 7554 7610 7865
= 1 7861
addS 7599 1
law 7868
subst 7867 7860 7856 7869 7865
subst 7859 7860 7817 7866 7870
= 7853 144
+ 7847 1
+ 7615 5
= 7873 7874
+ 7588 5
+ 7876 1
+ 7731 5
= 7877 7878
all 7879
spec 29 47 267
spec 7880 1 7881
spec 7875 5 7882
refl 7851
law 7884
subst 7872 7850 7855 7883 7885
subst 7854 7856 7817 7871 7886
addS 48 5
law 7888
subst 7849 7851 7817 7887 7889
+ 1 7839
= 7844 7891
refl 7842
law 7893
subst 7892 46 48 267 7894
subst 7845 7846 7817 7890 7895
mulS 6 1
law 7897
subst 7841 7842 7817 7896 7898
intro 7899
gen 7900
mp 7820 7838 7901
gen 7902
mp 51 7815 7903
intro 7904
* 39 144
= 7906 144
imp 44 7907
all 7908
* 39 0
= 7910 0
ind 44
mul0 39
law 7913
mp 7911 7912 7914
* 39 6
= 7916 1
+ 43 39
+ 3491 39
= 7919 1
+ 43 0
s 7921
+ 3491 0
s 7923
= 7924 1
s 43
s 3491
= 7927 144
refl 7926
law 7929
subst 7928 43 1 267 7930
= 7924 144
add0 43
law 7933
refl 7922
law 7935
subst 7932 7921 43 7934 7936
subst 7925 7926 144 7931 7937
addS 43 0
law 7939
subst 7920 7922 144 7938 7940
mulS 39 1
law 7942
subst 7917 7918 144 7941 7943
intro 7944
gen 7945
mp 7909 7915 7946
mp 45 7905 7947
intro 7948
= 4546 1
+ 7560 1
+ 7567 5
= 7952 1
spec 3 1 267
= 7952 13
refl 7951
law 7956
subst 7955 7560 0 7572 7957
subst 7953 2 1 7954 7958
mulS 1 0
law 7960
subst 7950 7951 1 7959 7961
gen 7962
mp 42 7949 7963
intro 7964
* 0 144
= 7966 0
imp 37 7967
all 7968
* 0 0
= 7970 0
ind 37
mul0 0
law 7973
mp 7971 7972 7974
* 0 6
= 7976 1
+ 36 0
+ 7785 0
= 7979 1
add0 36
law 7981
subst 7980 36 0 267 7982
mulS 0 1
law 7984
subst 7977 7978 0 7983 7985
intro 7986
gen 7987
mp 7969 7975 7988
mp 38 7965 7989
intro 7990
+ 78 18
= 7992 1
+ 7639 5
= 7994 1
+ 5 17
+ 7996 1
+ 17 78
+ 7998 1
= 7999 6098
spec 1985 17 1986
spec 8000 1 8001
= 7994 13
= 950 7755
spec 15 17 267
spec 8004 5 8005
refl 19
law 8007
subst 8003 18 7996 8006 8008
subst 7995 7997 31 8002 8009
= 1 7994
+ 7639 1
= 8012 6097
spec 2538 5 2539
spec 8013 1 8014
subst 8011 19 20 8015 8008
subst 7993 19 31 8010 8016
gen 8017
gen 8018
gen 8019
mp 35 7991 8020
intro 8021
+ 17 13
+ 1982 17
= 1 8024
spec 2538 1 2539
spec 1984 5 8026
refl 26
law 8028
subst 8025 26 8023 8027 8029
= 7992 950
= 25 7803
spec 15 5 267
spec 8032 1 8033
refl 20
law 8035
subst 8031 8 13 8034 8036
subst 7993 8023 26 8030 8037
subst 7995 20 26 8038 8015
gen 8039
gen 8040
gen 8041
mp 30 8022 8042
intro 8043
+ 18 144
+ 17 7681
= 8045 8046
imp 21 8047
all 8048
+ 8 0
+ 5 3543
= 8050 8051
ind 21
+ 18 0
= 8054 1
= 18 25
= 1 3545
refl 3543
law 8058
subst 8057 3543 1 3549 8059
refl 8
law 8061
subst 8056 1 3543 8060 8062
add0 8
law 8064
subst 8055 8 8051 8063 8065
mp 8052 8053 8066
+ 7639 6
= 8068 1
s 19
s 7994
= 8071 1
s 20
s 7992
= 8074 1
+ 17 9
+ 78 7716
= 8077 950
= 1 7712
refl 7681
law 8080
subst 8079 7681 9 7766 8081
refl 8076
law 8083
subst 8078 9 7681 8082 8084
= 1 8077
addS 17 8
law 8087
subst 8086 8076 8073 8088 8084
subst 8075 8076 8046 8085 8089
= 8071 144
refl 8070
law 8092
subst 8091 19 20 267 8093
subst 8072 8073 8046 8090 8094
addS 18 1
law 8096
subst 8069 8070 8046 8095 8097
intro 8098
gen 8099
mp 8049 8067 8100
gen 8101
gen 8102
mp 24 8044 8103
intro 8104
+ 144 5
= 7681 8106
imp 14 8107
all 8108
= 3543 2
ind 14
= 3545 1
+ 0 5
= 1 8113
refl 2
law 8115
subst 8114 2 1 7954 8116
subst 8112 1 2 8117 3549
mp 8110 8111 8118
= 7712 1
= 7716 1
s 13
+ 6 17
= 1 8123
spec 11 1 267
spec 10 5 8125
refl 8106
law 8127
subst 8124 8106 8122 8126 8128
= 7716 144
refl 9
law 8131
subst 8130 8 13 267 8132
subst 8121 8122 8106 8129 8133
subst 8120 9 8106 8134 7766
intro 8135
gen 8136
mp 8109 8119 8137
gen 8138
mp 16 8105 8139
intro 8140
+ 6 144
s 7681
= 8142 8143
imp 10 8144
all 8145
+ 144 0
= 8147 3544
ind 10
+ 6 0
= 8150 1
= 6 144
refl 144
law 8153
subst 8152 1 3543 8060 8154
add0 144
law 8156
subst 8151 144 3544 8155 8157
mp 8148 8149 8158
+ 7839 6
= 8160 1
s 7
+ 7839 5
s 8163
= 8164 1
s 9
s 7716
= 8167 144
refl 8166
law 8169
subst 8168 9 7681 8082 8170
= 8164 144
refl 8162
law 8173
subst 8172 7 9 267 8174
subst 8165 8166 8143 8171 8175
addS 6 1
law 8177
subst 8161 8162 8143 8176 8178
intro 8179
gen 8180
mp 8146 8159 8181
gen 8182
mp 12 8141 8183
intro 8184
+ 0 144
= 8186 144
imp 3 8187
all 8188
+ 0 0
= 8190 0
ind 3
add0 0
law 8193
mp 8191 8192 8194
+ 0 6
= 8196 1
s 2
s 8113
= 8199 144
refl 8198
law 8201
subst 8200 2 1 267 8202
addS 0 1
law 8204
subst 8197 8198 144 8203 8205
intro 8206
gen 8207
mp 8189 8195 8208
mp 4 8185 8209"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * (Nat.succ n5)) + (n3 * (Nat.succ n2))) * ((Nat.succ n5) * (Nat.succ n2))) + (((n4 * (Nat.succ n2)) + (n1 * (Nat.succ n5))) * ((Nat.succ n2) * (Nat.succ n5)))) = ((((n1 * (Nat.succ n5)) + (n4 * (Nat.succ n2))) * ((Nat.succ n5) * (Nat.succ n2))) + (((n3 * (Nat.succ n2)) + (n0 * (Nat.succ n5))) * ((Nat.succ n2) * (Nat.succ n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * (Nat.succ n5)) + (n3 * (Nat.succ n2))) * ((Nat.succ n5) * (Nat.succ n2))) + (((n4 * (Nat.succ n2)) + (n1 * (Nat.succ n5))) * ((Nat.succ n2) * (Nat.succ n5)))) = ((((n1 * (Nat.succ n5)) + (n4 * (Nat.succ n2))) * ((Nat.succ n5) * (Nat.succ n2))) + (((n3 * (Nat.succ n2)) + (n0 * (Nat.succ n5))) * ((Nat.succ n2) * (Nat.succ n5))))))))))) :=
  exportedNegative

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
