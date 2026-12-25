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
  peanis_table% "v n3
v n1
v n0
+ 1 2
* 1 2
+ 3 4
s 5
* 0 6
v n2
s 2
* 8 9
s 1
* 10 11
+ 7 12
* 8 6
* 0 9
* 15 11
+ 14 16
= 13 17
all 18
all 19
all 20
all 21"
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
* 54 1
* 17 44
= 67 68
all 69
all 70
all 71
v n4
+ 18 54
s 74
* 73 75
v n3
* 77 6
s 17
* 78 79
+ 76 80
= 81 1
* 5 17
* 1 83
* 5 77
* 1 85
* 1 17
* 1 77
+ 17 77
+ 85 89
+ 83 90
+ 88 91
+ 87 92
+ 86 93
+ 84 94
+ 8 44
s 96
* 17 97
s 1
* 77 99
* 100 6
+ 98 101
* 77 75
* 73 6
* 104 79
+ 103 105
= 1 106
= 106 1
+ 83 17
+ 87 109
+ 84 110
+ 85 77
+ 88 112
+ 86 113
+ 111 114
* 17 77
* 5 116
+ 116 77
+ 85 118
+ 117 119
* 17 73
* 5 121
* 5 73
+ 121 73
+ 123 124
+ 122 125
+ 120 126
= 127 1
+ 110 114
+ 84 129
+ 119 126
+ 117 131
+ 117 1
= 132 133
= 131 1
+ 86 92
+ 87 136
+ 122 1
+ 85 138
+ 85 1
+ 122 140
= 139 141
+ 121 8
+ 121 1
+ 5 144
= 143 145
all 146
hyp
spec 34 87 148
spec 147 86 149
spec 142 92 150
+ 109 114
+ 87 152
+ 118 126
+ 85 154
= 155 140
= 154 1
+ 88 90
+ 86 158
+ 83 159
+ 77 73
+ 121 161
+ 123 162
+ 122 163
+ 116 164
= 165 1
+ 83 158
+ 86 167
+ 116 163
+ 122 169
= 170 138
+ 123 1
+ 116 172
+ 116 1
+ 123 174
= 173 175
* 77 73
+ 177 8
+ 177 1
+ 5 179
= 178 180
all 181
spec 34 83 148
spec 182 88 183
spec 176 90 184
refl 168
law 186
subst 171 167 92 185 187
+ 116 138
+ 122 174
= 189 190
spec 182 86 183
spec 191 158 192
subst 166 168 136 188 193
+ 17 114
+ 83 195
+ 77 126
+ 116 197
= 198 174
= 197 1
+ 17 113
+ 86 201
+ 77 125
+ 122 203
= 204 138
= 203 1
+ 17 112
+ 88 207
+ 77 124
+ 123 209
= 210 172
+ 77 144
+ 77 1
+ 121 213
= 212 214
+ 73 8
+ 73 1
+ 5 217
= 216 218
all 219
spec 34 17 148
spec 220 85 221
spec 215 77 222
refl 208
law 224
subst 211 207 90 223 225
+ 77 172
+ 123 213
= 227 228
spec 220 88 221
spec 229 112 230
subst 206 208 158 226 231
refl 202
law 233
subst 205 201 158 232 234
+ 77 138
+ 122 213
= 236 237
spec 220 86 221
spec 238 113 239
subst 200 202 159 235 240
refl 196
law 242
subst 199 195 159 241 243
+ 118 1
+ 116 213
= 245 246
+ 177 5
+ 248 1
= 249 178
all 250
spec 23 83 148
spec 251 17 252
spec 247 114 253
subst 157 196 160 244 254
subst 157 160 136 194 255
refl 153
law 257
subst 156 152 136 256 258
+ 119 1
+ 85 245
= 260 261
+ 121 5
+ 263 1
= 264 143
all 265
spec 23 87 148
spec 266 109 267
spec 262 114 268
subst 135 153 137 259 269
subst 135 137 94 151 270
refl 130
law 272
subst 134 129 94 271 273
+ 120 1
+ 117 260
= 275 276
* 17 177
+ 278 5
+ 279 1
+ 278 8
= 280 281
all 282
spec 23 84 148
spec 283 110 284
spec 277 114 285
subst 128 130 95 274 286
+ 111 101
+ 120 105
= 289 275
= 105 1
+ 88 77
+ 39 5
* 292 293
+ 123 73
+ 39 17
* 295 296
= 297 1
+ 86 88
+ 299 112
+ 122 123
+ 301 1
+ 122 172
= 302 303
v n5
* 77 305
* 17 306
+ 307 5
+ 308 1
+ 307 8
= 309 310
all 311
spec 23 86 148
spec 312 88 313
spec 304 112 314
* 88 293
* 77 293
+ 316 317
* 123 296
* 73 296
+ 319 320
= 321 1
+ 299 317
+ 301 320
= 324 302
= 320 1
+ 77 85
+ 1 73
= 217 328
spec 15 77 148
spec 329 85 330
* 77 39
* 77 5
+ 332 333
* 73 39
* 73 17
+ 335 336
= 337 1
+ 77 333
+ 73 336
= 340 217
* 73 1
* 1 73
= 342 343
spec 51 77 148
spec 344 5 345
refl 339
law 347
subst 341 333 85 346 348
+ 1 336
= 337 350
spec 41 77 148
refl 334
law 353
subst 351 332 77 352 354
subst 338 339 327 349 355
+ 39 1
* 73 357
+ 335 342
= 358 359
* 305 8
* 305 5
* 305 1
+ 362 363
= 361 364
all 365
spec 59 77 148
spec 366 39 367
spec 360 5 368
subst 326 334 327 356 369
subst 326 327 112 331 370
refl 323
law 372
subst 325 317 112 371 373
+ 1 320
= 321 375
= 319 1
+ 88 86
+ 1 123
= 172 379
spec 15 88 148
spec 380 86 381
* 88 39
* 88 5
+ 383 384
* 123 39
* 123 17
+ 386 387
= 388 1
+ 88 384
+ 123 387
= 391 172
= 387 1
* 1 333
* 5 336
= 395 44
refl 394
law 397
subst 396 333 85 346 398
* 123 1
* 5 342
= 400 401
spec 71 1 148
spec 70 77 403
spec 402 5 404
subst 393 394 86 399 405
refl 390
law 407
subst 392 384 86 406 408
+ 1 387
= 388 410
spec 41 88 148
refl 385
law 413
subst 411 383 88 412 414
subst 389 390 378 409 415
* 123 357
+ 386 400
= 417 418
* 17 305
* 420 8
* 420 5
* 420 1
+ 422 423
= 421 424
all 425
spec 59 88 148
spec 426 39 427
spec 419 5 428
subst 377 385 378 416 429
subst 377 378 299 382 430
refl 318
law 432
subst 376 316 299 431 433
subst 322 323 300 374 434
* 295 1
+ 400 342
= 436 437
+ 420 5
* 439 1
+ 423 44
= 440 441
all 442
spec 65 88 148
spec 443 77 444
spec 438 293 445
subst 298 318 300 435 446
subst 298 300 114 315 447
* 292 6
* 295 79
= 450 436
= 79 1
+ 5 39
+ 1 17
= 25 454
spec 15 5 148
spec 455 39 456
+ 17 39
= 1 458
= 458 1
+ 5 0
s 461
+ 17 0
s 463
= 464 99
add0 5
law 466
refl 462
law 468
subst 465 461 5 467 469
addS 5 0
law 471
subst 460 462 6 470 472
refl 453
law 474
subst 459 453 6 473 475
subst 452 453 293 457 476
refl 449
law 478
subst 451 6 293 477 479
* 1 79
= 105 481
= 104 1
* 77 357
* 73 293
= 485 1
+ 77 88
spec 329 88 330
* 77 1
+ 332 489
* 73 5
+ 335 491
= 492 1
+ 77 489
+ 73 491
= 495 217
spec 344 1 345
refl 494
law 498
subst 496 489 88 497 499
+ 1 491
= 492 501
refl 490
law 503
subst 502 332 77 352 504
subst 493 494 487 500 505
spec 360 1 368
subst 486 490 487 506 507
subst 486 487 292 488 508
= 104 342
= 6 1
+ 1 39
spec 15 1 148
spec 14 39 513
= 1 453
= 453 1
+ 1 0
s 517
= 462 99
add0 1
law 520
refl 518
law 522
subst 519 517 1 521 523
addS 1 0
law 525
subst 516 518 99 524 526
refl 512
law 528
subst 515 512 99 527 529
subst 511 512 357 514 530
refl 100
law 532
subst 510 99 357 531 533
subst 483 484 292 509 534
refl 101
law 536
subst 482 100 292 535 537
subst 291 449 294 480 538
subst 291 294 114 448 539
refl 288
law 541
subst 290 101 114 540 542
+ 1 105
= 106 544
= 103 1
+ 49 5
+ 1 547
+ 39 548
* 17 549
+ 5 109
+ 39 551
* 77 552
= 553 1
+ 87 83
+ 84 555
+ 17 556
+ 85 116
+ 117 558
+ 77 559
= 560 1
+ 17 555
+ 84 562
+ 77 558
+ 117 564
= 565 133
= 564 1
+ 17 83
+ 87 568
+ 77 116
+ 85 570
= 571 140
+ 1 77
= 213 573
spec 15 17 148
spec 574 83 575
refl 569
law 577
subst 572 568 109 576 578
+ 77 140
+ 85 213
= 580 581
spec 220 87 221
spec 582 83 583
subst 567 569 110 579 584
refl 563
law 586
subst 566 562 110 585 587
+ 77 133
+ 117 213
= 589 590
spec 220 84 221
spec 591 555 592
subst 561 563 111 588 593
* 17 39
* 17 548
+ 595 596
* 77 551
+ 332 598
= 599 1
+ 17 596
+ 77 598
= 602 213
= 598 1
+ 84 83
+ 87 605
+ 85 133
+ 117 140
= 607 608
spec 147 84 149
spec 609 83 610
* 17 547
+ 55 612
* 77 109
+ 333 614
= 615 1
+ 87 612
+ 85 614
= 618 140
= 614 1
* 17 49
+ 621 54
* 77 83
* 77 17
+ 623 624
= 625 1
+ 84 54
+ 117 624
= 628 133
= 489 88
spec 51 17 148
spec 630 5 631
refl 627
law 633
subst 629 54 83 632 634
+ 1 624
= 625 636
= 623 1
* 1 54
* 5 624
= 640 44
refl 639
law 642
subst 641 54 83 632 643
* 87 5
* 85 1
* 5 489
= 646 647
spec 70 17 403
spec 648 5 649
* 55 5
* 333 17
= 652 87
spec 630 1 631
refl 651
law 655
subst 653 55 87 654 656
= 1 652
* 333 1
* 77 44
= 659 660
* 491 1
* 73 44
= 662 663
all 664
spec 71 17 148
spec 665 1 666
spec 661 5 667
subst 658 651 621 668 656
subst 638 651 645 657 669
subst 638 645 639 650 670
subst 638 639 84 644 671
refl 622
law 673
subst 637 621 84 672 674
subst 626 627 605 635 675
+ 83 1
* 77 677
+ 623 489
= 678 679
* 73 8
+ 491 342
= 681 682
all 683
spec 59 17 148
spec 684 49 685
spec 680 5 686
subst 620 622 605 676 687
refl 617
law 689
subst 619 612 605 688 690
+ 1 614
= 615 692
refl 613
law 694
subst 693 55 87 654 695
subst 616 617 606 691 696
* 77 8
+ 333 489
= 698 699
spec 684 1 685
spec 700 547 701
subst 604 613 606 697 702
subst 604 606 556 611 703
refl 601
law 705
subst 603 596 556 704 706
+ 1 598
= 599 708
spec 41 17 148
refl 597
law 711
subst 709 595 17 710 712
subst 600 601 557 707 713
= 484 490
spec 684 39 685
spec 715 548 716
subst 554 597 557 714 717
subst 554 557 111 594 718
= 103 489
= 75 1
+ 548 39
+ 551 39
= 723 1
+ 39 547
+ 1 725
+ 5 357
+ 39 8
= 727 728
spec 34 1 148
spec 33 39 730
spec 729 547 731
+ 547 39
+ 1 733
+ 109 39
+ 5 735
= 736 8
= 735 1
+ 49 293
+ 83 357
+ 39 677
= 740 741
+ 116 8
+ 5 174
= 743 744
all 745
spec 34 49 148
spec 746 39 747
spec 742 5 748
+ 49 453
+ 83 458
= 751 677
refl 750
law 753
subst 752 453 293 457 754
+ 109 1
+ 83 25
= 756 757
+ 116 5
+ 759 1
= 760 743
all 761
spec 23 49 148
spec 762 5 763
spec 758 39 764
subst 738 750 739 755 765
subst 738 739 725 749 766
refl 734
law 768
subst 737 733 725 767 769
+ 551 1
+ 5 756
= 771 772
spec 23 1 148
spec 22 547 774
spec 773 39 775
subst 724 734 726 770 776
subst 724 726 549 732 777
s 548
= 1 723
+ 548 0
s 781
+ 551 0
s 783
= 784 99
add0 548
law 786
refl 782
law 788
subst 785 781 548 787 789
addS 548 0
law 791
subst 724 782 779 790 792
refl 722
law 794
subst 780 722 779 793 795
= 75 99
= 74 1
+ 13 49
+ 5 17
+ 800 83
= 801 1
+ 5 49
+ 1 803
+ 5 568
= 805 8
spec 455 49 456
refl 804
law 808
subst 806 803 547 807 809
+ 800 1
= 811 31
spec 22 5 774
spec 812 49 813
subst 802 804 548 810 814
+ 13 44
+ 800 54
= 817 811
= 55 87
spec 51 5 148
spec 819 1 820
refl 816
law 822
subst 818 44 49 821 823
+ 1 54
= 74 825
spec 455 1 456
refl 96
law 828
subst 826 8 13 827 829
subst 798 816 799 824 830
subst 798 799 548 815 831
refl 97
law 833
subst 797 96 548 832 834
subst 721 779 722 796 835
subst 721 722 549 778 836
refl 98
law 838
subst 720 97 549 837 839
subst 546 550 111 719 840
refl 102
law 842
subst 545 98 111 841 843
subst 108 288 115 543 844
subst 108 115 95 287 845
subst 107 102 95 846 843
+ 114 111
+ 126 120
= 849 1
+ 84 93
+ 86 851
+ 122 133
+ 117 138
= 853 854
+ 307 1
+ 5 856
= 310 857
all 858
spec 34 86 148
spec 859 84 860
spec 855 93 861
+ 113 111
+ 86 863
+ 125 120
+ 122 865
= 866 138
= 865 1
+ 87 91
+ 84 869
+ 88 870
+ 116 162
+ 85 872
+ 117 873
+ 123 874
= 875 1
+ 88 869
+ 84 877
+ 123 873
+ 117 879
= 880 133
+ 123 140
+ 85 172
= 882 883
+ 420 8
+ 420 1
+ 5 886
= 885 887
all 888
spec 34 88 148
spec 889 87 890
spec 884 91 891
refl 878
law 893
subst 881 877 93 892 894
+ 123 133
+ 117 172
= 896 897
spec 889 84 890
spec 898 869 899
subst 876 878 851 895 900
+ 112 111
+ 88 902
+ 124 120
+ 123 904
= 905 172
= 904 1
+ 83 89
+ 87 908
+ 84 909
+ 85 910
+ 116 161
+ 85 912
+ 117 913
+ 121 914
= 915 1
+ 85 909
+ 84 917
+ 121 913
+ 117 919
= 920 133
= 919 1
+ 85 908
+ 87 923
+ 121 912
+ 85 925
= 926 140
+ 121 174
+ 116 144
= 928 929
+ 306 8
+ 306 1
+ 5 932
= 931 933
all 934
spec 34 85 148
spec 935 83 936
spec 930 89 937
refl 924
law 939
subst 927 923 91 938 940
+ 121 140
+ 85 144
= 942 943
spec 935 87 936
spec 944 908 945
subst 922 924 869 941 946
refl 918
law 948
subst 921 917 869 947 949
+ 121 133
+ 117 144
= 951 952
spec 935 84 936
spec 953 909 954
subst 916 918 870 950 955
+ 77 111
+ 85 957
+ 73 120
+ 121 959
= 960 144
= 959 1
+ 77 110
+ 84 963
+ 73 119
+ 117 965
= 966 133
= 965 1
+ 77 109
+ 87 969
+ 73 118
+ 85 971
= 972 140
= 971 1
+ 77 17
+ 83 975
+ 73 77
+ 116 977
= 978 174
spec 329 17 330
refl 976
law 981
subst 979 975 89 980 982
+ 73 174
+ 116 217
= 984 985
+ 305 8
+ 305 1
+ 5 988
= 987 989
all 990
spec 34 77 148
spec 991 83 992
spec 986 17 993
subst 974 976 908 983 994
refl 970
law 996
subst 973 969 908 995 997
+ 73 140
+ 85 217
= 999 1000
spec 991 87 992
spec 1001 109 1002
subst 968 970 909 998 1003
refl 964
law 1005
subst 967 963 909 1004 1006
+ 73 133
+ 117 217
= 1008 1009
spec 991 84 992
spec 1010 110 1011
subst 962 964 910 1007 1012
refl 958
law 1014
subst 961 957 910 1013 1015
+ 124 1
+ 121 217
= 1017 1018
+ 306 5
+ 1020 1
= 1021 931
all 1022
spec 23 85 148
spec 1023 77 1024
spec 1019 111 1025
subst 907 958 911 1016 1026
subst 907 911 870 956 1027
refl 903
law 1029
subst 906 902 870 1028 1030
+ 125 1
+ 123 1017
= 1032 1033
+ 439 1
= 1035 885
all 1036
spec 23 88 148
spec 1037 112 1038
spec 1034 111 1039
subst 868 903 871 1031 1040
subst 868 871 851 901 1041
refl 864
law 1043
subst 867 863 851 1042 1044
+ 126 1
+ 122 1032
= 1046 1047
spec 312 113 313
spec 1048 111 1049
subst 850 864 852 1045 1050
subst 850 852 95 862 1051
* 17 99
* 1053 6
+ 114 1054
+ 126 80
= 1056 1046
= 80 1
+ 87 17
* 1059 293
* 112 296
= 1061 1
+ 84 87
+ 1063 109
+ 117 85
+ 1065 1
= 1066 608
spec 283 87 284
spec 1067 109 1068
* 87 293
* 17 293
+ 1070 1071
* 85 296
* 77 296
+ 1073 1074
= 1075 1
+ 1063 1071
+ 1065 1074
= 1078 1066
= 1074 1
+ 595 54
+ 332 624
= 1082 1
+ 17 54
+ 77 624
= 1085 213
refl 1084
law 1087
subst 1086 54 83 632 1088
= 1082 636
refl 1081
law 1091
subst 1090 595 17 710 1092
subst 1083 1084 568 1089 1093
spec 715 5 716
subst 1080 1081 568 1094 1095
subst 1080 568 109 576 1096
refl 1077
law 1098
subst 1079 1071 109 1097 1099
+ 1 1074
= 1075 1101
= 1073 1
+ 87 84
+ 1 85
= 140 1105
spec 15 87 148
spec 1106 84 1107
* 87 39
+ 1109 645
* 85 39
* 85 17
+ 1111 1112
= 1113 1
+ 87 645
+ 85 1112
= 1116 140
= 1112 1
subst 1118 639 84 644 650
refl 1115
law 1120
subst 1117 645 84 1119 1121
+ 1 1112
= 1113 1123
spec 41 87 148
refl 1110
law 1126
subst 1124 1109 87 1125 1127
subst 1114 1115 1104 1122 1128
* 85 357
+ 1111 646
= 1130 1131
* 121 8
* 121 5
* 121 1
+ 1134 1135
= 1133 1136
all 1137
spec 59 87 148
spec 1138 39 1139
spec 1132 5 1140
subst 1103 1110 1104 1129 1141
subst 1103 1104 1063 1108 1142
refl 1072
law 1144
subst 1102 1070 1063 1143 1145
subst 1076 1077 1064 1100 1146
* 112 1
+ 646 489
= 1148 1149
* 263 1
+ 1135 44
= 1151 1152
all 1153
spec 65 87 148
spec 1154 17 1155
spec 1150 293 1156
subst 1062 1072 1064 1147 1157
subst 1062 1064 111 1069 1158
* 1059 6
* 112 79
= 1161 1148
refl 1160
law 1163
subst 1162 6 293 477 1164
= 80 481
= 78 1
* 17 357
= 317 1
+ 17 87
spec 574 87 575
+ 595 55
= 334 1
+ 17 55
= 339 213
refl 1174
law 1176
subst 1175 55 87 654 1177
+ 1 333
= 334 1179
refl 1172
law 1181
subst 1180 595 17 710 1182
subst 1173 1174 1170 1178 1183
spec 715 1 716
subst 1169 1172 1170 1184 1185
subst 1169 1170 1059 1171 1186
= 78 489
refl 1053
law 1189
subst 1188 99 357 531 1190
subst 1167 1168 1059 1187 1191
refl 1054
law 1193
subst 1166 1053 1059 1192 1194
subst 1058 1160 1060 1165 1195
subst 1058 1060 111 1159 1196
refl 1055
law 1198
subst 1057 1054 111 1197 1199
+ 1 80
= 81 1201
* 77 97
= 76 1
* 77 549
* 73 552
= 1206 1
+ 88 85
+ 86 1208
+ 77 1209
+ 123 121
+ 122 1211
+ 73 1212
= 1213 1
+ 77 1208
+ 86 1215
+ 73 1211
+ 122 1217
= 1218 138
= 1217 1
+ 88 327
+ 73 121
+ 123 1222
= 1223 172
refl 1221
law 1225
subst 1224 327 112 331 1226
+ 73 172
+ 123 217
= 1228 1229
spec 991 88 992
spec 1230 85 1231
subst 1220 1221 113 1227 1232
refl 1216
law 1234
subst 1219 1215 113 1233 1235
+ 73 138
+ 122 217
= 1237 1238
spec 991 86 992
spec 1239 1208 1240
subst 1214 1216 114 1236 1241
* 77 548
+ 332 1243
* 73 551
+ 335 1245
= 1246 1
+ 77 1243
+ 73 1245
= 1249 217
= 1245 1
+ 86 85
+ 88 1252
+ 123 138
= 1254 303
spec 889 86 890
spec 1255 85 1256
* 77 547
+ 489 1258
* 73 109
+ 491 1260
= 1261 1
+ 88 1258
+ 123 1260
= 1264 172
= 1260 1
* 77 49
+ 1267 333
* 73 83
+ 1269 336
= 1270 1
+ 86 333
+ 122 336
= 1273 138
refl 1272
law 1275
subst 1274 333 85 346 1276
= 1270 350
= 1269 1
* 489 5
* 491 17
= 1281 87
refl 1280
law 1283
subst 1282 489 88 497 1284
= 1 1281
* 362 1
* 305 44
= 1287 1288
all 1289
spec 71 77 148
spec 1290 1 1291
spec 664 5 1292
subst 1286 1280 1267 1293 1284
subst 1279 1280 384 1285 1294
subst 1279 384 394 405 1295
subst 1279 394 86 399 1296
refl 1268
law 1298
subst 1278 1267 86 1297 1299
subst 1271 1272 1252 1277 1300
* 73 677
+ 1269 342
= 1302 1303
spec 366 49 367
spec 1304 5 1305
subst 1266 1268 1252 1301 1306
refl 1263
law 1308
subst 1265 1258 1252 1307 1309
+ 1 1260
= 1261 1311
refl 1259
law 1313
subst 1312 489 88 497 1314
subst 1262 1263 1253 1310 1315
spec 366 1 367
spec 683 547 1317
subst 1251 1259 1253 1316 1318
subst 1251 1253 1209 1257 1319
refl 1248
law 1321
subst 1250 1243 1209 1320 1322
+ 1 1245
= 1246 1324
refl 1244
law 1326
subst 1325 332 77 352 1327
subst 1247 1248 1210 1323 1328
spec 360 548 368
subst 1207 1244 1210 1329 1330
subst 1207 1210 114 1242 1331
= 76 342
refl 1203
law 1334
subst 1333 97 549 837 1335
subst 1204 1205 114 1332 1336
+ 1203 1054
refl 1338
law 1339
subst 1202 1203 114 1337 1340
subst 82 1055 848 1200 1341
subst 82 848 95 1052 1342
subst 82 95 102 847 1343
gen 1344
gen 1345
gen 1346
gen 1347
intro 1348
* 54 99
* 5 99
* 17 1351
= 1350 1352
imp 69 1353
all 1354
* 44 0
* 1 0
* 5 1357
= 1356 1358
ind 69
* 54 0
= 1361 1
= 0 1
* 5 0
* 17 0
= 1365 55
= 1 1364
mul0 1
law 1368
refl 1357
law 1370
subst 1367 1357 0 1369 1371
refl 1364
law 1373
subst 1366 0 1357 1372 1374
= 1 1365
mul0 5
law 1377
subst 1376 1364 0 1378 1374
subst 1363 1364 1358 1375 1379
mul0 44
law 1381
subst 1362 0 1358 1380 1382
mp 1359 1360 1383
* 624 6
= 1385 1
+ 67 54
* 624 5
+ 1388 624
= 1389 1
+ 68 54
* 77 54
+ 1392 624
= 1393 1
+ 44 5
* 17 1395
+ 54 17
* 77 1397
= 1398 489
* 17 6
= 1 1400
mulS 5 1
law 1402
refl 1351
law 1404
subst 1401 1351 1395 1403 1405
refl 1396
law 1407
subst 1399 1395 1351 1406 1408
= 1 1398
+ 54 1
* 77 1411
+ 1392 489
= 1412 1413
spec 684 44 685
spec 1414 5 1415
subst 1410 1396 1391 1416 1408
subst 1394 1396 1352 1409 1417
= 1389 636
refl 1387
law 1420
subst 1419 67 68 148 1421
subst 1390 1391 1352 1418 1422
mulS 54 1
law 1424
subst 1386 1387 1352 1423 1425
intro 1426
gen 1427
mp 1355 1384 1428
gen 1429
gen 1430
mp 72 1349 1431
intro 1432
* 975 5
= 1434 1
* 1 18
* 5 975
= 1437 1
+ 87 49
+ 85 83
= 1440 1
+ 55 49
+ 333 83
+ 333 1
= 1443 1444
spec 51 1 148
spec 50 5 1446
refl 1442
law 1448
subst 1445 49 44 1447 1449
+ 1 83
= 1440 1451
spec 50 17 1446
refl 1439
law 1454
subst 1452 87 55 1453 1455
subst 1441 1442 62 1450 1456
* 5 213
+ 85 44
= 1458 1459
spec 59 1 148
spec 58 17 1461
spec 1460 5 1462
subst 1438 1439 62 1457 1463
* 975 1
* 1 975
= 1465 1466
spec 51 18 148
spec 1467 1 1468
subst 1435 1436 62 1464 1469
gen 1470
gen 1471
gen 1472
mp 66 1433 1473
intro 1474
+ 5 99
* 17 1476
+ 54 1053
= 1477 1478
imp 57 1479
all 1480
* 5 517
+ 44 1364
= 1482 1483
ind 57
* 17 461
= 1486 1
= 54 1
+ 44 0
+ 54 0
= 1490 1411
refl 1489
law 1492
subst 1491 0 1364 1379 1493
= 1 1490
add0 44
law 1496
subst 1495 1489 44 1497 1493
subst 1488 1489 1483 1494 1498
= 1486 55
refl 1482
law 1501
subst 1500 517 1 521 1502
subst 1487 44 1483 1499 1503
mp 1484 1485 1504
+ 17 6
* 77 1506
= 1507 1
* 17 9
s 18
* 77 1510
= 1511 1
+ 53 17
* 77 18
+ 1514 77
= 1515 1
+ 56 17
+ 624 333
+ 1518 77
= 1519 1
+ 55 17
+ 54 1521
+ 333 77
+ 624 1523
+ 624 1
= 1524 1525
= 1 78
mulS 17 1
law 1528
subst 1527 1053 1521 1529 1190
refl 1522
law 1531
subst 1526 1521 1053 1530 1532
+ 1518 1
+ 624 1444
= 1534 1535
* 73 77
+ 1537 5
+ 1538 1
+ 1537 8
= 1539 1540
all 1541
spec 23 54 148
spec 1542 55 1543
spec 1536 17 1544
subst 1520 1522 1478 1533 1545
= 1515 573
refl 1513
law 1548
subst 1547 53 56 148 1549
subst 1516 1517 1478 1546 1550
mulS 17 8
law 1552
subst 1512 1513 1478 1551 1553
= 1507 489
addS 5 1
law 1556
refl 1477
law 1558
subst 1555 1476 9 1557 1559
subst 1508 1509 1478 1554 1560
intro 1561
gen 1562
mp 1481 1505 1563
gen 1564
gen 1565
mp 60 1475 1566
intro 1567
* 99 5
= 1351 1569
imp 50 1570
all 1571
= 1357 36
ind 50
= 1364 1
* 0 5
= 1 1576
spec 37 1 148
refl 36
law 1579
subst 1577 36 0 1578 1580
subst 1575 0 36 1581 1369
mp 1573 1574 1582
= 1400 1
= 1397 1
* 6 17
= 1 1586
spec 47 1 148
spec 46 5 1588
refl 1569
law 1590
subst 1587 1569 547 1589 1591
= 1397 454
refl 1395
law 1594
subst 1593 44 49 148 1595
subst 1585 547 1569 1592 1596
subst 1584 1395 1569 1597 1403
intro 1598
gen 1599
mp 1572 1583 1600
gen 1601
mp 52 1568 1602
intro 1603
* 6 99
+ 1351 99
= 1605 1606
imp 46 1607
all 1608
* 99 0
+ 1357 0
= 1610 1611
ind 46
* 6 0
= 1614 1
+ 1364 0
= 1 1616
add0 1357
law 1618
refl 1611
law 1620
subst 1617 1611 1357 1619 1621
subst 1363 1357 1611 1622 1372
mul0 99
law 1624
subst 1615 0 1611 1623 1625
mp 1612 1613 1626
* 79 6
= 1628 1
+ 43 6
* 79 5
+ 1631 79
= 1632 1
+ 45 6
+ 54 5
+ 1635 79
= 1636 1
+ 45 5
s 1638
+ 1635 17
s 1640
= 1641 1
+ 1395 1
s 1643
+ 1397 5
s 1645
= 1646 1
+ 1395 99
+ 1397 6
+ 1 6
= 1649 1650
refl 1648
law 1652
subst 1651 1395 1351 1406 1653
= 1 1649
addS 1395 1
law 1656
subst 1655 1648 1644 1657 1653
subst 1647 1648 1606 1654 1658
= 1641 99
+ 1635 1
+ 1411 5
= 1661 1662
+ 624 5
+ 1664 1
+ 1525 5
= 1665 1666
all 1667
spec 29 44 148
spec 1668 1 1669
spec 1663 5 1670
refl 1639
law 1672
subst 1660 1638 1643 1671 1673
subst 1642 1644 1606 1659 1674
addS 45 5
law 1676
subst 1637 1639 1606 1675 1677
+ 1 79
= 1632 1679
refl 1630
law 1681
subst 1680 43 45 148 1682
subst 1633 1634 1606 1678 1683
mulS 6 1
law 1685
subst 1629 1630 1606 1684 1686
intro 1687
gen 1688
mp 1609 1627 1689
gen 1690
mp 48 1604 1691
intro 1692
* 5 39
= 1694 1
+ 1357 1
+ 1364 5
= 1697 1
spec 3 1 148
= 1697 13
refl 1696
law 1701
subst 1700 1357 0 1369 1702
subst 1698 2 1 1699 1703
mulS 1 0
law 1705
subst 1695 1696 1 1704 1706
gen 1707
mp 42 1693 1708
intro 1709
* 0 99
= 1711 0
imp 37 1712
all 1713
* 0 0
= 1715 0
ind 37
mul0 0
law 1718
mp 1716 1717 1719
* 0 6
= 1721 1
+ 36 0
+ 1576 0
= 1724 1
add0 36
law 1726
subst 1725 36 0 148 1727
mulS 0 1
law 1729
subst 1722 1723 0 1728 1730
intro 1731
gen 1732
mp 1714 1720 1733
mp 38 1710 1734
intro 1735
+ 77 18
= 1737 1
+ 975 5
= 1739 1
+ 89 1
+ 17 213
= 1741 1742
+ 77 5
+ 1744 1
+ 77 8
= 1745 1746
all 1747
spec 23 5 148
spec 1748 17 1749
spec 1743 1 1750
= 1739 13
spec 574 5 575
refl 19
law 1754
subst 1752 18 800 1753 1755
subst 1740 811 31 1751 1756
= 1 1739
+ 975 1
+ 77 25
= 1759 1760
+ 73 5
+ 1762 1
= 1763 216
all 1764
spec 23 17 148
spec 1765 5 1766
spec 1761 1 1767
subst 1758 19 20 1768 1755
subst 1738 19 31 1757 1769
gen 1770
gen 1771
gen 1772
mp 35 1736 1773
intro 1774
+ 17 13
+ 1744 17
= 1 1777
spec 1765 1 1766
spec 1747 5 1779
refl 26
law 1781
subst 1778 26 1776 1780 1782
= 1737 213
refl 20
law 1785
subst 1784 8 13 827 1786
subst 1738 1776 26 1783 1787
subst 1740 20 26 1788 1768
gen 1789
gen 1790
gen 1791
mp 30 1775 1792
intro 1793
+ 18 99
+ 17 1476
= 1795 1796
imp 21 1797
all 1798
+ 8 0
+ 5 517
= 1800 1801
ind 21
+ 18 0
= 1804 1
= 18 25
= 1 461
refl 517
law 1808
subst 1807 517 1 521 1809
refl 8
law 1811
subst 1806 1 517 1810 1812
add0 8
law 1814
subst 1805 8 1801 1813 1815
mp 1802 1803 1816
+ 975 6
= 1818 1
s 19
s 1739
= 1821 1
s 20
s 1737
= 1824 1
+ 17 9
+ 77 1510
= 1827 213
= 1 1506
refl 1476
law 1830
subst 1829 1476 9 1557 1831
refl 1826
law 1833
subst 1828 9 1476 1832 1834
= 1 1827
addS 17 8
law 1837
subst 1836 1826 1823 1838 1834
subst 1825 1826 1796 1835 1839
= 1821 99
refl 1820
law 1842
subst 1841 19 20 148 1843
subst 1822 1823 1796 1840 1844
addS 18 1
law 1846
subst 1819 1820 1796 1845 1847
intro 1848
gen 1849
mp 1799 1817 1850
gen 1851
gen 1852
mp 24 1794 1853
intro 1854
+ 99 5
= 1476 1856
imp 14 1857
all 1858
= 517 2
ind 14
= 461 1
+ 0 5
= 1 1863
refl 2
law 1865
subst 1864 2 1 1699 1866
subst 1862 1 2 1867 521
mp 1860 1861 1868
= 1506 1
= 1510 1
s 13
+ 6 17
= 1 1873
spec 11 1 148
spec 10 5 1875
refl 1856
law 1877
subst 1874 1856 1872 1876 1878
= 1510 99
refl 9
law 1881
subst 1880 8 13 148 1882
subst 1871 1872 1856 1879 1883
subst 1870 9 1856 1884 1557
intro 1885
gen 1886
mp 1859 1869 1887
gen 1888
mp 16 1855 1889
intro 1890
+ 6 99
s 1476
= 1892 1893
imp 10 1894
all 1895
+ 99 0
= 1897 518
ind 10
+ 6 0
= 1900 1
= 6 99
refl 99
law 1903
subst 1902 1 517 1810 1904
add0 99
law 1906
subst 1901 99 518 1905 1907
mp 1898 1899 1908
+ 79 6
= 1910 1
s 7
+ 79 5
s 1913
= 1914 1
s 9
s 1510
= 1917 99
refl 1916
law 1919
subst 1918 9 1476 1832 1920
= 1914 99
refl 1912
law 1923
subst 1922 7 9 148 1924
subst 1915 1916 1893 1921 1925
addS 6 1
law 1927
subst 1911 1912 1893 1926 1928
intro 1929
gen 1930
mp 1896 1909 1931
gen 1932
mp 12 1891 1933
intro 1934
+ 0 99
= 1936 99
imp 3 1937
all 1938
+ 0 0
= 1940 0
ind 3
add0 0
law 1943
mp 1941 1942 1944
+ 0 6
= 1946 1
s 2
s 1863
= 1949 99
refl 1948
law 1951
subst 1950 2 1 148 1952
addS 0 1
law 1954
subst 1947 1948 99 1953 1955
intro 1956
gen 1957
mp 1939 1945 1958
mp 4 1935 1959"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * (Nat.succ ((n2 + n3) + (n2 * n3)))) + ((n1 * (Nat.succ n3)) * (Nat.succ n2))) = ((n1 * (Nat.succ ((n2 + n3) + (n2 * n3)))) + ((n0 * (Nat.succ n3)) * (Nat.succ n2)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * (Nat.succ ((n2 + n3) + (n2 * n3)))) + ((n1 * (Nat.succ n3)) * (Nat.succ n2))) = ((n1 * (Nat.succ ((n2 + n3) + (n2 * n3)))) + ((n0 * (Nat.succ n3)) * (Nat.succ n2)))))))) :=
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
