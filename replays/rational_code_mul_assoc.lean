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
  peanis_table% "v n8
v n5
* 0 1
v n7
v n4
* 3 4
+ 2 5
v n2
* 6 7
* 3 1
* 0 4
+ 9 10
v n1
* 11 12
+ 8 13
v n6
s 15
v n3
s 17
v n0
s 19
* 18 20
* 16 21
* 14 22
* 1 7
* 4 12
+ 24 25
* 3 26
* 4 7
* 1 12
+ 28 29
* 0 30
+ 27 31
* 16 18
* 33 20
* 32 34
+ 23 35
* 11 7
* 6 12
+ 37 38
* 39 22
* 0 26
* 3 30
+ 41 42
* 43 34
+ 40 44
= 36 45
all 46
all 47
all 48
all 49
all 50
all 51
all 52
all 53
all 54"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
* 50 1
* 17 40
= 63 64
all 65
all 66
all 67
v n5
v n3
* 69 70
v n4
* 72 17
+ 71 73
* 74 5
* 72 70
* 69 17
+ 76 77
* 78 1
+ 75 79
* 70 5
+ 81 51
* 69 82
* 70 1
+ 50 84
* 72 85
+ 83 86
= 80 87
all 88
all 89
all 90
all 91
all 92
all 93
v n7
s 95
s 72
* 97 6
* 96 98
* 1 99
v n8
v n6
* 102 70
+ 103 77
* 101 104
v n9
* 102 17
+ 71 107
* 106 108
+ 105 109
* 96 97
* 111 6
* 110 112
+ 100 113
* 101 102
* 106 69
+ 115 116
* 117 70
* 106 102
* 101 69
+ 119 120
* 121 17
+ 118 122
* 123 99
* 106 104
* 101 108
+ 125 126
* 127 112
+ 124 128
= 114 129
* 72 5
+ 77 131
* 101 132
* 69 5
+ 73 134
* 95 135
+ 133 136
* 95 72
+ 120 138
* 139 17
* 95 69
* 101 72
+ 141 142
* 143 5
+ 140 144
* 121 70
* 117 17
+ 146 147
= 1 148
* 117 1
+ 146 150
* 69 1
+ 103 152
* 106 153
* 102 1
+ 71 155
* 101 156
+ 154 157
= 151 158
v n10
* 160 95
+ 161 119
* 162 5
* 106 95
* 160 102
+ 164 165
* 166 1
+ 163 167
* 95 5
+ 169 155
* 160 170
* 102 5
* 95 1
+ 172 173
* 106 174
+ 171 175
= 168 176
all 177
v n11
* 179 101
* 160 17
+ 180 181
* 182 5
* 160 101
* 179 17
+ 184 185
* 186 1
+ 183 187
* 101 5
+ 189 51
* 179 190
* 101 1
+ 50 192
* 160 193
+ 191 194
= 188 195
all 196
all 197
v n12
* 199 70
+ 200 185
* 201 5
* 179 70
* 199 17
+ 203 204
* 205 1
+ 202 206
* 199 82
* 179 85
+ 208 209
= 207 210
all 211
all 212
all 213
v n13
* 215 70
+ 216 73
* 217 5
* 215 17
+ 76 219
* 220 1
+ 218 221
* 215 82
+ 223 86
= 222 224
all 225
all 226
all 227
all 228
hyp
spec 93 101 230
spec 229 95 231
spec 214 69 232
spec 198 72 233
spec 178 17 234
spec 159 5 235
refl 145
law 237
subst 149 145 137 236 238
* 127 99
+ 240 113
+ 100 128
= 241 242
* 95 132
* 101 135
+ 244 245
* 143 17
* 139 5
+ 247 248
= 1 123
* 121 1
+ 118 251
* 101 153
* 106 156
+ 253 254
= 252 255
* 166 5
* 162 1
+ 257 258
* 106 170
* 160 174
+ 260 261
= 259 262
all 263
* 186 5
* 182 1
+ 265 266
* 160 190
* 179 193
+ 268 269
= 267 270
all 271
all 272
* 205 5
* 201 1
+ 274 275
* 179 82
* 199 85
+ 277 278
= 276 279
all 280
all 281
all 282
+ 200 73
* 284 5
+ 76 204
* 286 1
+ 285 287
+ 208 86
= 288 289
all 290
all 291
all 292
all 293
spec 93 95 230
spec 294 101 295
spec 283 69 296
spec 273 72 297
spec 264 17 298
spec 256 5 299
refl 249
law 301
subst 250 249 246 300 302
* 110 1
+ 240 304
* 110 99
* 127 1
+ 306 307
= 305 308
s 102
s 70
s 1
* 311 312
* 310 313
* 310 311
* 315 312
= 1 112
* 111 1
* 97 1
* 96 319
= 318 320
s 101
* 322 5
* 323 1
* 322 40
= 324 325
all 326
spec 67 310 230
spec 327 311 328
spec 321 312 329
refl 316
law 331
subst 317 316 314 330 332
+ 240 1
+ 1 240
= 334 335
* 246 314
* 137 314
spec 15 338 230
spec 336 337 339
subst 309 314 316 333 340
subst 243 246 249 303 341
subst 130 137 145 239 342
gen 343
gen 344
gen 345
gen 346
gen 347
gen 348
gen 349
gen 350
gen 351
intro 352
* 102 72
+ 354 71
* 355 17
* 69 72
+ 357 103
* 358 5
+ 356 359
= 360 1
* 17 69
* 1 362
* 70 72
* 1 364
* 17 72
* 5 366
* 70 69
* 5 368
+ 367 369
+ 365 370
+ 363 371
+ 73 81
* 102 373
* 70 17
+ 375 131
* 69 376
+ 374 377
= 1 378
= 378 1
+ 363 369
+ 365 367
+ 381 382
* 70 102
* 5 384
* 72 102
* 17 386
+ 385 387
* 72 69
* 5 389
* 17 368
+ 390 391
+ 388 392
= 393 1
+ 369 382
+ 363 395
+ 387 392
+ 385 397
+ 385 1
= 398 399
= 397 1
+ 369 367
+ 365 402
+ 387 391
+ 390 404
+ 390 1
= 405 406
+ 387 1
+ 1 387
= 408 409
spec 15 369 230
spec 410 367 411
refl 403
law 413
subst 407 402 370 412 414
+ 387 406
+ 390 408
= 416 417
* 69 95
* 70 419
+ 420 8
+ 420 1
+ 5 422
= 421 423
all 424
spec 34 369 230
spec 425 365 426
spec 418 367 427
subst 401 403 371 415 428
refl 396
law 430
subst 400 395 371 429 431
+ 388 1
+ 385 408
= 433 434
* 72 95
* 17 436
+ 437 5
+ 438 1
+ 437 8
= 439 440
all 441
spec 23 363 230
spec 442 369 443
spec 435 382 444
subst 394 396 372 432 445
+ 381 86
+ 388 377
= 448 433
= 377 1
* 1 70
* 5 17
+ 451 452
* 72 453
* 5 72
* 17 70
+ 455 456
* 69 457
= 458 1
* 72 451
* 72 452
+ 460 461
* 69 455
* 69 456
+ 463 464
= 465 1
+ 365 461
+ 390 464
= 468 406
= 464 1
* 5 73
* 17 71
= 472 51
* 1 69
= 152 474
spec 47 72 230
spec 475 17 476
refl 471
law 478
subst 473 73 366 477 479
* 455 17
* 362 1
* 17 152
= 482 483
* 81 1
* 70 40
= 485 486
all 487
spec 67 5 230
spec 488 72 489
spec 484 17 490
* 131 17
* 77 70
= 493 451
spec 475 5 476
refl 492
law 496
subst 494 131 455 495 497
= 1 493
* 77 1
* 69 51
= 500 501
* 172 1
* 102 40
= 503 504
all 505
spec 67 72 230
spec 506 5 507
spec 502 17 508
subst 499 492 461 509 497
subst 470 492 481 498 510
subst 470 481 471 491 511
subst 470 471 367 480 512
refl 467
law 514
subst 469 461 367 513 515
+ 1 464
= 465 517
= 463 1
* 1 76
* 5 357
= 521 40
spec 475 70 476
refl 520
law 524
subst 522 76 364 523 525
* 1 72
* 527 70
* 5 69
* 529 1
* 5 152
= 530 531
spec 67 1 230
spec 66 72 533
spec 532 70 534
* 72 1
* 536 70
* 134 72
= 538 527
spec 475 1 476
refl 537
law 541
subst 539 536 527 540 542
= 1 538
* 134 1
* 69 40
= 545 546
spec 506 1 507
spec 547 70 548
subst 544 537 460 549 542
subst 519 537 528 543 550
subst 519 528 520 535 551
subst 519 520 365 526 552
refl 462
law 554
subst 518 460 365 553 555
subst 466 467 382 516 556
+ 455 1
* 69 558
+ 463 152
= 559 560
* 102 8
+ 172 155
= 562 563
all 564
spec 55 72 230
spec 565 451 566
spec 561 452 567
subst 459 462 382 557 568
= 377 152
= 376 1
+ 452 451
+ 456 1
+ 1 456
= 573 574
spec 15 452 230
spec 575 451 576
+ 452 84
+ 456 131
= 579 573
= 536 527
spec 47 70 230
spec 581 1 582
refl 578
law 584
subst 580 84 451 583 585
+ 1 131
= 376 587
= 84 451
spec 47 17 230
spec 589 5 590
refl 85
law 592
subst 588 50 452 591 593
subst 571 578 572 586 594
subst 571 572 453 577 595
refl 86
law 597
subst 570 85 453 596 598
subst 450 454 382 569 599
refl 447
law 601
subst 449 86 382 600 602
+ 1 377
= 378 604
= 374 1
* 1 17
* 5 70
+ 607 608
* 69 609
+ 608 366
* 102 611
= 612 1
* 69 607
* 69 608
+ 614 615
* 102 608
* 102 366
+ 617 618
= 619 1
+ 363 615
+ 385 618
= 622 399
= 618 1
* 5 71
* 17 354
= 626 51
* 1 102
= 155 628
spec 47 69 230
spec 629 70 630
refl 625
law 632
subst 627 71 368 631 633
* 529 70
* 17 102
* 636 1
* 17 155
= 637 638
spec 488 69 489
spec 639 70 640
* 134 70
* 107 72
= 643 527
spec 629 5 630
refl 642
law 646
subst 644 134 529 645 647
= 1 643
* 107 1
* 102 51
= 650 651
* 169 1
* 95 40
= 653 654
all 655
spec 67 69 230
spec 656 5 657
spec 652 70 658
subst 649 642 615 659 647
subst 624 642 635 648 660
subst 624 635 625 641 661
subst 624 625 369 634 662
refl 621
law 664
subst 623 615 369 663 665
+ 1 618
= 619 667
= 617 1
* 1 77
* 5 103
= 671 40
spec 629 17 630
refl 670
law 674
subst 672 77 362 673 675
* 474 17
* 5 102
* 678 1
* 5 155
= 679 680
spec 66 69 533
spec 681 17 682
* 152 17
* 172 70
= 685 451
spec 629 1 630
refl 684
law 688
subst 686 152 474 687 689
= 1 685
spec 656 1 657
spec 505 17 692
subst 691 684 614 693 689
subst 669 684 677 690 694
subst 669 677 670 683 695
subst 669 670 363 676 696
refl 616
law 698
subst 668 614 363 697 699
subst 620 621 381 666 700
+ 608 1
* 102 702
+ 617 155
= 703 704
* 95 8
+ 169 173
= 706 707
all 708
spec 55 69 230
spec 709 607 710
spec 705 608 711
subst 613 616 381 701 712
= 374 155
= 373 1
+ 608 607
+ 366 1
+ 1 366
= 717 718
spec 15 608 230
spec 719 607 720
+ 608 51
+ 366 81
= 723 717
spec 589 1 590
refl 722
law 726
subst 724 51 607 725 727
+ 1 81
= 373 729
spec 581 5 582
refl 82
law 732
subst 730 81 608 731 733
subst 715 722 716 728 734
subst 715 716 609 721 735
refl 83
law 737
subst 714 82 609 736 738
subst 606 610 381 713 739
refl 87
law 741
subst 605 83 381 740 742
subst 380 447 383 603 743
subst 380 383 372 446 744
subst 379 87 372 745 742
+ 363 365
+ 370 747
+ 391 387
+ 385 390
+ 749 750
= 751 1
+ 365 369
+ 363 753
+ 367 754
+ 390 387
+ 385 756
+ 391 757
= 758 1
+ 367 753
+ 363 760
+ 391 756
+ 385 762
= 763 399
+ 391 406
+ 391 1
+ 390 766
= 765 767
* 70 386
+ 769 8
+ 769 1
+ 5 771
= 770 772
all 773
spec 34 367 230
spec 774 365 775
spec 768 369 776
refl 761
law 778
subst 764 760 371 777 779
+ 391 399
+ 385 766
= 781 782
spec 774 363 775
spec 783 753 784
subst 759 761 372 780 785
+ 369 747
+ 367 787
+ 387 750
+ 391 789
= 790 766
= 789 1
+ 369 365
+ 363 793
+ 387 390
+ 385 795
= 796 399
spec 410 365 411
refl 794
law 799
subst 797 793 753 798 800
+ 387 399
= 802 434
spec 425 363 426
spec 803 365 804
subst 792 794 754 801 805
refl 788
law 807
subst 791 787 754 806 808
+ 749 1
+ 391 408
= 810 811
+ 769 5
+ 813 1
= 814 770
all 815
spec 23 367 230
spec 816 369 817
spec 812 747 818
subst 752 788 755 809 819
subst 752 755 372 786 820
+ 370 79
+ 749 359
= 823 810
= 359 1
+ 362 364
* 826 1
+ 384 389
* 828 5
= 829 1
* 364 1
+ 482 831
* 384 5
* 389 5
+ 833 834
= 835 1
+ 363 831
+ 385 834
= 838 399
= 834 1
* 70 527
* 72 529
= 842 1
* 451 72
* 455 1
* 5 536
= 845 846
spec 66 70 533
spec 847 72 848
* 84 72
* 131 69
= 851 474
refl 850
law 853
subst 852 84 451 583 854
= 1 851
* 131 1
* 72 40
= 857 858
all 547
spec 67 70 230
spec 860 1 861
spec 859 72 862
subst 856 850 841 863 854
subst 843 850 844 855 864
subst 843 844 365 849 865
* 70 536
* 72 134
= 868 536
refl 867
law 870
subst 869 536 527 540 871
* 389 1
* 72 152
= 873 874
spec 860 72 861
spec 875 1 876
subst 840 867 841 872 877
subst 840 841 365 866 878
refl 837
law 880
subst 839 831 365 879 881
+ 1 834
= 835 883
= 833 1
* 17 474
* 70 678
= 887 1
* 607 69
* 608 1
* 5 84
= 890 891
spec 66 17 533
spec 892 69 893
* 51 69
* 81 102
= 896 628
refl 895
law 898
subst 897 51 607 725 899
= 1 896
all 859
spec 67 17 230
spec 902 1 903
spec 487 69 904
subst 901 895 886 905 899
subst 888 895 889 900 906
subst 888 889 363 894 907
* 70 172
= 909 84
refl 483
law 911
subst 910 152 474 687 912
* 384 1
* 70 155
= 914 915
spec 902 69 903
spec 916 1 917
subst 885 483 886 913 918
subst 885 886 363 908 919
refl 832
law 921
subst 884 482 363 920 922
subst 836 837 747 882 923
* 828 1
+ 914 873
= 925 926
+ 436 5
* 928 1
* 436 1
+ 930 40
= 929 931
all 932
spec 61 362 230
spec 933 364 934
spec 927 1 935
subst 830 832 747 924 936
= 359 45
= 358 1
+ 364 362
+ 389 1
+ 1 389
= 941 942
spec 15 364 230
spec 943 362 944
+ 364 77
+ 389 103
= 947 941
refl 946
law 949
subst 948 77 362 673 950
+ 1 103
= 358 952
refl 78
law 954
subst 953 76 364 523 955
subst 939 946 940 951 956
subst 939 940 826 945 957
refl 79
law 959
subst 938 78 826 958 960
subst 825 827 747 937 961
refl 822
law 963
subst 824 79 747 962 964
+ 1 359
= 360 966
= 356 1
+ 366 368
* 969 5
+ 368 386
* 971 17
= 972 1
* 366 5
* 368 5
+ 974 975
* 368 17
* 386 17
+ 977 978
= 979 1
+ 367 975
+ 391 978
= 982 766
= 978 1
* 70 529
* 72 636
= 986 1
* 608 69
* 366 1
* 17 536
= 989 990
spec 488 70 489
spec 991 69 992
* 81 69
* 73 102
= 995 628
refl 994
law 997
subst 996 81 608 731 998
= 1 995
* 73 1
* 72 51
= 1001 1002
spec 860 5 861
spec 1003 69 1004
subst 1000 994 985 1005 998
subst 987 994 988 999 1006
subst 987 988 369 993 1007
* 70 134
* 72 107
= 1010 536
refl 1009
law 1012
subst 1011 134 529 645 1013
* 386 1
* 72 155
= 1015 1016
spec 860 69 861
spec 1017 5 1018
subst 984 1009 985 1014 1019
subst 984 985 369 1008 1020
refl 981
law 1022
subst 983 975 369 1021 1023
+ 1 978
= 979 1025
= 977 1
* 17 455
* 70 362
= 1029 1
* 452 72
* 456 1
* 17 84
= 1032 1033
spec 488 17 489
spec 1034 72 1035
* 50 72
* 375 69
= 1038 474
refl 1037
law 1040
subst 1039 50 452 591 1041
= 1 1038
* 375 1
* 70 51
= 1044 1045
spec 902 5 903
spec 1046 72 1047
subst 1043 1037 1028 1048 1041
subst 1030 1037 1031 1042 1049
subst 1030 1031 367 1036 1050
* 17 131
* 70 77
= 1053 84
refl 1052
law 1055
subst 1054 131 455 495 1056
* 368 1
* 70 152
= 1058 1059
spec 902 72 903
spec 1060 5 1061
subst 1027 1052 1028 1057 1062
subst 1027 1028 367 1051 1063
refl 976
law 1065
subst 1026 974 367 1064 1066
subst 980 981 370 1024 1067
* 971 1
+ 1058 1015
= 1069 1070
+ 386 5
* 1072 1
+ 1015 40
= 1073 1074
all 1075
spec 61 366 230
spec 1076 368 1077
spec 1071 5 1078
subst 973 976 370 1068 1079
= 356 607
= 355 1
+ 368 366
+ 386 1
+ 1 386
= 1084 1085
spec 15 368 230
spec 1086 366 1087
+ 368 73
+ 386 71
= 1090 1084
refl 1089
law 1092
subst 1091 73 366 477 1093
+ 1 71
= 355 1095
refl 74
law 1097
subst 1096 71 368 631 1098
subst 1082 1089 1083 1094 1099
subst 1082 1083 969 1088 1100
refl 75
law 1102
subst 1081 74 969 1101 1103
subst 968 970 370 1080 1104
refl 80
law 1106
subst 967 75 370 1105 1107
subst 361 822 748 965 1108
subst 361 748 372 821 1109
subst 361 372 87 746 1110
gen 1111
gen 1112
gen 1113
gen 1114
gen 1115
gen 1116
mp 94 353 1117
intro 1118
* 50 312
* 5 312
* 17 1121
= 1120 1122
imp 65 1123
all 1124
* 40 0
* 1 0
* 5 1127
= 1126 1128
ind 65
* 50 0
= 1131 1
= 0 1
* 5 0
* 17 0
= 1135 51
= 1 1134
mul0 1
law 1138
refl 1127
law 1140
subst 1137 1127 0 1139 1141
refl 1134
law 1143
subst 1136 0 1127 1142 1144
= 1 1135
mul0 5
law 1147
subst 1146 1134 0 1148 1144
subst 1133 1134 1128 1145 1149
mul0 40
law 1151
subst 1132 0 1128 1150 1152
mp 1129 1130 1153
* 375 6
= 1155 1
+ 63 50
* 375 5
+ 1158 375
= 1159 1
+ 64 50
* 70 50
+ 1162 375
= 1163 1
+ 40 5
* 17 1165
+ 50 17
* 70 1167
= 1168 84
* 17 6
= 1 1170
mulS 5 1
law 1172
refl 1121
law 1174
subst 1171 1121 1165 1173 1175
refl 1166
law 1177
subst 1169 1165 1121 1176 1178
= 1 1168
+ 50 1
* 70 1181
+ 1162 84
= 1182 1183
* 72 8
+ 131 536
= 1185 1186
all 1187
spec 55 17 230
spec 1188 40 1189
spec 1184 5 1190
subst 1180 1166 1161 1191 1178
subst 1164 1166 1122 1179 1192
+ 1 375
= 1159 1194
refl 1157
law 1196
subst 1195 63 64 230 1197
subst 1160 1161 1122 1193 1198
mulS 50 1
law 1200
subst 1156 1157 1122 1199 1201
intro 1202
gen 1203
mp 1125 1154 1204
gen 1205
gen 1206
mp 68 1119 1207
intro 1208
+ 70 17
* 1210 5
= 1211 1
* 1 18
* 5 1210
= 1214 1
+ 607 45
+ 608 452
= 1217 1
+ 51 45
+ 81 452
+ 81 1
= 1220 1221
spec 47 1 230
spec 46 5 1223
refl 1219
law 1225
subst 1222 45 40 1224 1226
+ 1 452
= 1217 1228
spec 46 17 1223
refl 1216
law 1231
subst 1229 607 51 1230 1232
subst 1218 1219 58 1227 1233
+ 70 1
* 5 1235
+ 608 40
= 1236 1237
spec 55 1 230
spec 54 17 1239
spec 1238 5 1240
subst 1215 1216 58 1234 1241
* 1210 1
* 1 1210
= 1243 1244
spec 47 18 230
spec 1245 1 1246
subst 1212 1213 58 1242 1247
gen 1248
gen 1249
gen 1250
mp 62 1209 1251
intro 1252
+ 5 312
* 17 1254
* 17 312
+ 50 1256
= 1255 1257
imp 53 1258
all 1259
+ 1 0
* 5 1261
+ 40 1134
= 1262 1263
ind 53
+ 5 0
* 17 1266
= 1267 1
= 50 1
+ 40 0
+ 50 0
= 1271 1181
refl 1270
law 1273
subst 1272 0 1134 1149 1274
= 1 1271
add0 40
law 1277
subst 1276 1270 40 1278 1274
subst 1269 1270 1263 1275 1279
= 1267 51
add0 1
law 1282
refl 1262
law 1284
subst 1281 1261 1 1283 1285
subst 1268 40 1263 1280 1286
mp 1264 1265 1287
+ 17 6
* 70 1289
= 1290 1
* 17 9
s 18
* 70 1293
= 1294 1
+ 49 17
* 70 18
+ 1297 70
= 1298 1
+ 52 17
+ 375 81
+ 1301 70
= 1302 1
+ 51 17
+ 50 1304
+ 81 70
+ 375 1306
+ 375 1
= 1307 1308
* 70 6
= 1 1310
mulS 17 1
law 1312
refl 1256
law 1314
subst 1311 1256 1304 1313 1315
refl 1305
law 1317
subst 1309 1304 1256 1316 1318
+ 1301 1
+ 375 1221
= 1320 1321
+ 76 5
+ 1323 1
+ 76 8
= 1324 1325
all 1326
spec 23 50 230
spec 1327 51 1328
spec 1322 17 1329
subst 1303 1305 1257 1319 1330
+ 1 70
= 1298 1332
refl 1296
law 1334
subst 1333 49 52 230 1335
subst 1299 1300 1257 1331 1336
mulS 17 8
law 1338
subst 1295 1296 1257 1337 1339
= 1290 84
addS 5 1
law 1342
refl 1255
law 1344
subst 1341 1254 9 1343 1345
subst 1291 1292 1257 1340 1346
intro 1347
gen 1348
mp 1260 1288 1349
gen 1350
gen 1351
mp 56 1253 1352
intro 1353
* 312 5
= 1121 1355
imp 46 1356
all 1357
= 1127 36
ind 46
= 1134 1
* 0 5
= 1 1362
spec 37 1 230
refl 36
law 1365
subst 1363 36 0 1364 1366
subst 1361 0 36 1367 1139
mp 1359 1360 1368
= 1170 1
= 1167 1
+ 45 5
* 6 17
= 1 1373
spec 43 1 230
spec 42 5 1375
refl 1355
law 1377
subst 1374 1355 1372 1376 1378
+ 1 17
= 1167 1380
refl 1165
law 1382
subst 1381 40 45 230 1383
subst 1371 1372 1355 1379 1384
subst 1370 1165 1355 1385 1173
intro 1386
gen 1387
mp 1358 1369 1388
gen 1389
mp 48 1354 1390
intro 1391
* 6 312
+ 1121 312
= 1393 1394
imp 42 1395
all 1396
* 312 0
+ 1127 0
= 1398 1399
ind 42
* 6 0
= 1402 1
+ 1134 0
= 1 1404
add0 1127
law 1406
refl 1399
law 1408
subst 1405 1399 1127 1407 1409
subst 1133 1127 1399 1410 1142
mul0 312
law 1412
subst 1403 0 1399 1411 1413
mp 1400 1401 1414
s 17
* 1416 6
= 1417 1
+ 39 6
* 1416 5
+ 1420 1416
= 1421 1
+ 41 6
+ 50 5
+ 1424 1416
= 1425 1
+ 41 5
s 1427
+ 1424 17
s 1429
= 1430 1
+ 1165 1
s 1432
+ 1167 5
s 1434
= 1435 1
+ 1165 312
+ 1167 6
+ 1 6
= 1438 1439
refl 1437
law 1441
subst 1440 1165 1121 1176 1442
= 1 1438
addS 1165 1
law 1445
subst 1444 1437 1433 1446 1442
subst 1436 1437 1394 1443 1447
= 1430 312
+ 1424 1
+ 1181 5
= 1450 1451
+ 375 5
+ 1453 1
+ 1308 5
= 1454 1455
all 1456
spec 29 40 230
spec 1457 1 1458
spec 1452 5 1459
refl 1428
law 1461
subst 1449 1427 1432 1460 1462
subst 1431 1433 1394 1448 1463
addS 41 5
law 1465
subst 1426 1428 1394 1464 1466
+ 1 1416
= 1421 1468
refl 1419
law 1470
subst 1469 39 41 230 1471
subst 1422 1423 1394 1467 1472
mulS 6 1
law 1474
subst 1418 1419 1394 1473 1475
intro 1476
gen 1477
mp 1397 1415 1478
gen 1479
mp 44 1392 1480
intro 1481
* 0 312
= 1483 0
imp 37 1484
all 1485
* 0 0
= 1487 0
ind 37
mul0 0
law 1490
mp 1488 1489 1491
* 0 6
= 1493 1
+ 36 0
+ 1362 0
= 1496 1
add0 36
law 1498
subst 1497 36 0 230 1499
mulS 0 1
law 1501
subst 1494 1495 0 1500 1502
intro 1503
gen 1504
mp 1486 1492 1505
mp 38 1482 1506
intro 1507
+ 70 18
= 1509 1
+ 1210 5
= 1511 1
+ 5 17
+ 1513 1
+ 17 70
+ 1515 1
+ 17 1235
= 1516 1517
+ 70 5
+ 1519 1
+ 70 8
= 1520 1521
all 1522
spec 23 5 230
spec 1523 17 1524
spec 1518 1 1525
= 1511 13
= 1235 1332
spec 15 17 230
spec 1528 5 1529
refl 19
law 1531
subst 1527 18 1513 1530 1532
subst 1512 1514 31 1526 1533
= 1 1511
+ 1210 1
+ 70 25
= 1536 1537
+ 72 5
+ 1539 1
+ 72 8
= 1540 1541
all 1542
spec 23 17 230
spec 1543 5 1544
spec 1538 1 1545
subst 1535 19 20 1546 1532
subst 1510 19 31 1534 1547
gen 1548
gen 1549
gen 1550
mp 35 1508 1551
intro 1552
+ 17 13
+ 1519 17
= 1 1555
spec 1543 1 1544
spec 1522 5 1557
refl 26
law 1559
subst 1556 26 1554 1558 1560
= 1509 1235
= 25 1380
spec 15 5 230
spec 1563 1 1564
refl 20
law 1566
subst 1562 8 13 1565 1567
subst 1510 1554 26 1561 1568
subst 1512 20 26 1569 1546
gen 1570
gen 1571
gen 1572
mp 30 1553 1573
intro 1574
+ 18 312
+ 17 1254
= 1576 1577
imp 21 1578
all 1579
+ 8 0
+ 5 1261
= 1581 1582
ind 21
+ 18 0
= 1585 1
= 18 25
= 1 1266
refl 1261
law 1589
subst 1588 1261 1 1283 1590
refl 8
law 1592
subst 1587 1 1261 1591 1593
add0 8
law 1595
subst 1586 8 1582 1594 1596
mp 1583 1584 1597
+ 1210 6
= 1599 1
s 19
s 1511
= 1602 1
s 20
s 1509
= 1605 1
+ 17 9
+ 70 1293
= 1608 1235
= 1 1289
refl 1254
law 1611
subst 1610 1254 9 1343 1612
refl 1607
law 1614
subst 1609 9 1254 1613 1615
= 1 1608
addS 17 8
law 1618
subst 1617 1607 1604 1619 1615
subst 1606 1607 1577 1616 1620
= 1602 312
refl 1601
law 1623
subst 1622 19 20 230 1624
subst 1603 1604 1577 1621 1625
addS 18 1
law 1627
subst 1600 1601 1577 1626 1628
intro 1629
gen 1630
mp 1580 1598 1631
gen 1632
gen 1633
mp 24 1575 1634
intro 1635
+ 312 5
= 1254 1637
imp 14 1638
all 1639
= 1261 2
ind 14
= 1266 1
+ 0 5
= 1 1644
spec 3 1 230
refl 2
law 1647
subst 1645 2 1 1646 1648
subst 1643 1 2 1649 1283
mp 1641 1642 1650
= 1289 1
= 1293 1
s 13
+ 6 17
= 1 1655
spec 11 1 230
spec 10 5 1657
refl 1637
law 1659
subst 1656 1637 1654 1658 1660
= 1293 312
refl 9
law 1663
subst 1662 8 13 230 1664
subst 1653 1654 1637 1661 1665
subst 1652 9 1637 1666 1343
intro 1667
gen 1668
mp 1640 1651 1669
gen 1670
mp 16 1636 1671
intro 1672
+ 6 312
s 1254
= 1674 1675
imp 10 1676
all 1677
+ 312 0
s 1261
= 1679 1680
ind 10
+ 6 0
= 1683 1
= 6 312
refl 312
law 1686
subst 1685 1 1261 1591 1687
add0 312
law 1689
subst 1684 312 1680 1688 1690
mp 1681 1682 1691
+ 1416 6
= 1693 1
s 7
+ 1416 5
s 1696
= 1697 1
s 9
s 1293
= 1700 312
refl 1699
law 1702
subst 1701 9 1254 1613 1703
= 1697 312
refl 1695
law 1706
subst 1705 7 9 230 1707
subst 1698 1699 1675 1704 1708
addS 6 1
law 1710
subst 1694 1695 1675 1709 1711
intro 1712
gen 1713
mp 1678 1692 1714
gen 1715
mp 12 1673 1716
intro 1717
+ 0 312
= 1719 312
imp 3 1720
all 1721
+ 0 0
= 1723 0
ind 3
add0 0
law 1726
mp 1724 1725 1727
+ 0 6
= 1729 1
s 2
s 1644
= 1732 312
refl 1731
law 1734
subst 1733 2 1 230 1735
addS 0 1
law 1737
subst 1730 1731 312 1736 1738
intro 1739
gen 1740
mp 1722 1728 1741
mp 4 1718 1742"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((n0 * n3) + (n1 * n4)) * n6) + (((n1 * n3) + (n0 * n4)) * n7)) * ((Nat.succ n2) * ((Nat.succ n5) * (Nat.succ n8)))) + (((n1 * ((n3 * n6) + (n4 * n7))) + (n0 * ((n4 * n6) + (n3 * n7)))) * (((Nat.succ n2) * (Nat.succ n5)) * (Nat.succ n8)))) = ((((((n1 * n3) + (n0 * n4)) * n6) + (((n0 * n3) + (n1 * n4)) * n7)) * ((Nat.succ n2) * ((Nat.succ n5) * (Nat.succ n8)))) + (((n0 * ((n3 * n6) + (n4 * n7))) + (n1 * ((n4 * n6) + (n3 * n7)))) * (((Nat.succ n2) * (Nat.succ n5)) * (Nat.succ n8)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((n0 * n3) + (n1 * n4)) * n6) + (((n1 * n3) + (n0 * n4)) * n7)) * ((Nat.succ n2) * ((Nat.succ n5) * (Nat.succ n8)))) + (((n1 * ((n3 * n6) + (n4 * n7))) + (n0 * ((n4 * n6) + (n3 * n7)))) * (((Nat.succ n2) * (Nat.succ n5)) * (Nat.succ n8)))) = ((((((n1 * n3) + (n0 * n4)) * n6) + (((n0 * n3) + (n1 * n4)) * n7)) * ((Nat.succ n2) * ((Nat.succ n5) * (Nat.succ n8)))) + (((n0 * ((n3 * n6) + (n4 * n7))) + (n1 * ((n4 * n6) + (n3 * n7)))) * (((Nat.succ n2) * (Nat.succ n5)) * (Nat.succ n8)))))))))))))) :=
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
