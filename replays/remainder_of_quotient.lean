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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
= 4 0
v n2
= 11 0
imp 10 12
v n5
= 3 14
imp 15 6
all 16
imp 17 6
v n1
s 19
+ 20 2
v n6
= 21 22
imp 23 6
all 24
imp 25 6
v n3
* 14 27
+ 28 2
= 29 22
imp 30 6
imp 26 31
imp 32 6
imp 33 6
all 34
imp 35 6
imp 18 36
imp 37 6
imp 13 38
imp 39 6
* 27 4
= 41 0
= 19 14
imp 42 43
* 4 14
= 3 45
imp 46 6
all 47
imp 48 6
s 11
+ 50 2
= 51 45
imp 52 6
all 53
imp 54 6
* 45 2
+ 56 11
= 57 22
imp 58 6
all 59
imp 60 6
imp 61 6
imp 55 62
imp 63 6
imp 49 64
imp 65 6
imp 44 66
imp 67 6
= 2 0
imp 10 69
* 14 19
+ 71 2
= 72 11
imp 73 6
imp 26 74
imp 75 6
imp 76 6
all 77
imp 78 6
imp 18 79
imp 80 6
imp 70 81
imp 82 6
= 27 0
= 2 11
imp 84 85
= 21 4
imp 87 6
all 88
imp 89 6
* 4 2
+ 91 19
= 92 27
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 9 99
imp 100 6
imp 86 101
imp 102 6
imp 83 103
imp 68 104
imp 40 105
imp 9 106
all 107
all 108
all 109
all 110
all 111
all 112"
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
= 5 0
imp 251 252
= 202 107
imp 254 89
all 255
imp 256 89
= 7 122
imp 258 89
all 259
imp 260 89
* 107 17
+ 262 1
= 263 122
imp 264 89
imp 261 265
imp 266 89
imp 267 89
all 268
imp 269 89
imp 257 270
imp 271 89
imp 253 272
imp 273 89
imp 241 274
all 275
all 276
all 277
all 278
imp 252 177
= 202 17
imp 281 89
all 282
imp 283 89
imp 284 244
imp 285 89
imp 280 286
imp 287 89
imp 288 89
all 289
imp 290 89
all 291
all 292
= 1 107
imp 251 294
* 107 1
+ 296 5
= 297 122
imp 298 89
all 299
imp 300 89
imp 301 89
imp 236 302
imp 303 89
imp 257 304
imp 305 89
imp 295 306
imp 307 89
imp 241 308
all 309
all 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 186 317
all 318
all 319
= 202 69
imp 321 89
all 322
imp 323 89
imp 206 324
imp 284 325
all 326
all 327
= 1 17
imp 252 329
+ 70 5
= 331 107
imp 332 89
all 333
imp 334 89
imp 335 89
imp 317 336
imp 337 89
imp 284 338
imp 339 89
imp 330 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
all 346
s 122
+ 348 1
v n5
s 350
= 349 351
imp 352 89
all 353
imp 354 89
* 348 5
+ 356 107
= 357 350
* 348 1
+ 359 17
= 360 350
imp 361 190
imp 358 362
imp 355 363
all 364
all 365
all 366
all 367
all 368
all 369
+ 214 1
= 371 350
imp 372 89
all 373
imp 374 89
* 122 107
+ 376 17
= 377 350
imp 378 89
imp 375 379
imp 380 89
= 7 350
imp 382 89
all 383
imp 384 89
* 122 5
+ 386 1
= 387 350
imp 388 89
imp 385 389
imp 390 89
= 107 5
= 17 1
imp 393 89
imp 392 394
imp 395 89
imp 391 396
imp 381 397
all 398
all 399
all 400
all 401
all 402
all 403
imp 308 241
imp 274 405
imp 257 406
all 407
all 408
all 409
all 410
imp 308 238
imp 274 412
all 413
all 414
all 415
all 416
all 239
imp 418 89
imp 288 419
all 420
all 421
all 422
= 349 107
imp 424 89
all 425
imp 426 89
s 128
+ 428 1
= 429 130
imp 430 89
all 431
imp 432 89
imp 103 433
imp 427 434
all 435
all 436
all 437
all 438
* 17 6
= 371 440
imp 441 89
all 442
imp 443 89
imp 288 444
imp 284 445
all 446
all 447
all 448
+ 143 1
= 450 122
imp 451 89
all 452
imp 453 89
imp 190 454
imp 454 190
imp 456 89
imp 455 457
imp 458 89
imp 274 459
imp 257 460
all 461
all 462
all 463
all 464
imp 251 177
imp 261 452
imp 467 89
imp 468 89
all 469
imp 470 89
imp 257 471
imp 472 89
imp 466 473
imp 474 89
imp 475 99
imp 274 476
all 477
all 478
all 479
all 480
= 122 0
imp 482 89
= 107 0
imp 484 329
= 202 122
imp 486 89
all 487
imp 488 89
* 122 1
+ 490 5
= 491 107
imp 492 89
all 493
imp 494 89
imp 495 89
imp 261 496
imp 497 89
imp 489 498
imp 499 89
imp 485 500
imp 501 89
hyp
* 122 350
= 504 0
imp 505 177
v n6
* 350 507
= 202 508
imp 509 89
all 510
imp 511 89
v n7
* 507 513
= 7 514
imp 515 89
all 516
imp 517 89
* 508 5
+ 519 1
= 520 513
imp 521 89
imp 518 522
imp 523 89
imp 524 89
all 525
imp 526 89
imp 512 527
imp 528 89
imp 506 529
imp 530 89
imp 531 89
all 532
v n8
= 237 534
imp 535 89
imp 236 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 284 541
imp 542 89
imp 280 543
imp 544 89
imp 545 89
all 546
imp 547 89
* 107 122
spec 292 350 503
spec 548 549 550
= 5 107
imp 482 552
= 202 350
imp 554 89
all 555
imp 556 89
= 155 350
imp 558 89
all 559
imp 560 89
* 350 1
+ 562 17
= 563 122
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
imp 557 570
imp 571 89
imp 553 572
imp 573 89
= 7 513
imp 575 89
all 576
imp 577 89
* 507 17
+ 579 1
= 580 107
imp 581 89
imp 578 582
imp 583 89
imp 584 89
all 585
= 202 507
imp 587 89
all 588
imp 589 89
= 350 0
imp 591 252
imp 586 89
imp 590 593
imp 594 89
imp 592 595
mp 594 503 503
intro 597
intro 598
mp 596 503 599
intro 600
dne 601
= 0 350
imp 603 89
= 2 507
imp 605 89
all 606
imp 607 89
= 0 1
imp 609 89
imp 610 206
imp 97 611
spec 196 0 503
spec 612 350 613
spec 97 350 503
mp 608 614 615
refl 0
law 617
subst 177 0 350 503 618
mp 591 503 619
intro 620
mp 604 616 621
mp 590 602 622
= 17 122
imp 591 624
= 371 507
imp 626 89
all 627
imp 628 89
* 507 1
+ 630 107
= 631 350
imp 632 89
all 633
imp 634 89
imp 635 89
imp 629 636
imp 637 89
imp 590 638
imp 639 89
imp 625 640
imp 641 89
* 350 5
+ 643 17
= 644 122
imp 645 89
imp 629 646
imp 647 89
= 580 350
imp 649 89
imp 578 650
imp 651 89
= 507 0
= 1 350
imp 653 654
= 202 513
imp 656 89
all 657
imp 658 89
* 513 1
+ 660 5
= 661 507
imp 662 89
all 663
imp 664 89
imp 665 89
imp 578 666
imp 667 89
imp 659 668
imp 669 89
imp 655 670
imp 671 89
imp 652 672
= 7 534
imp 674 89
all 675
imp 676 89
* 513 5
+ 678 1
= 679 507
imp 680 89
imp 677 681
imp 682 89
= 513 0
= 1 507
imp 684 685
= 202 534
imp 687 89
all 688
imp 689 89
* 534 1
+ 691 5
= 692 513
imp 693 89
all 694
imp 695 89
imp 696 89
imp 677 697
imp 698 89
imp 690 699
imp 700 89
imp 686 701
imp 702 89
imp 683 703
all 704
= 237 513
imp 706 89
imp 236 707
imp 708 89
= 1 513
imp 251 710
= 297 534
imp 712 89
all 713
imp 714 89
imp 715 89
imp 236 716
imp 717 89
imp 257 718
imp 719 89
imp 711 720
imp 721 89
imp 709 722
all 723
all 724
spec 312 122 503
spec 725 350 726
spec 705 5 727
spec 673 17 728
+ 507 1
= 730 107
imp 731 89
all 732
imp 733 89
imp 734 89
+ 513 1
= 736 5
imp 737 89
all 738
imp 739 89
imp 740 89
imp 741 578
spec 319 350 503
spec 742 17 743
= 349 122
imp 745 89
all 746
imp 747 89
spec 167 107 503
+ 514 1
= 750 122
imp 751 89
all 752
imp 753 89
= 349 514
imp 755 89
all 756
imp 757 89
+ 351 1
* 513 534
= 759 760
imp 761 89
all 762
imp 763 89
+ 760 1
= 765 5
imp 766 89
all 767
imp 768 89
= 759 5
imp 770 89
all 771
imp 772 89
imp 769 773
imp 764 774
s 507
+ 776 1
= 777 17
imp 778 89
all 779
imp 780 89
= 777 5
imp 782 89
all 783
imp 784 89
imp 103 785
imp 781 786
all 787
spec 120 214 503
spec 788 508 789
spec 775 107 790
* 514 1
+ 792 122
= 793 534
imp 794 89
all 795
imp 796 89
imp 797 89
imp 758 798
= 202 514
imp 800 89
all 801
imp 802 89
= 508 0
= 107 513
imp 804 805
imp 799 89
imp 803 807
imp 808 89
imp 806 809
mp 808 503 503
intro 811
intro 812
mp 810 503 813
intro 814
dne 815
= 202 678
imp 817 89
all 818
imp 819 89
imp 206 820
imp 659 821
spec 327 350 503
spec 822 507 823
mp 590 824 503
= 0 507
imp 826 89
= 2 513
imp 828 89
all 829
imp 830 89
spec 612 507 613
spec 97 507 503
mp 831 832 833
subst 177 0 507 503 618
mp 653 503 835
intro 836
mp 827 834 837
mp 659 825 838
mp 803 816 839
mp 758 503 503
intro 841
intro 842
mp 799 840 843
intro 844
dne 845
mp 758 791 846
* 513 507
+ 848 1
= 849 122
imp 850 89
all 851
imp 852 89
= 750 848
imp 854 89
all 855
imp 856 89
* 534 513
= 765 858
imp 859 89
all 860
imp 861 89
+ 858 1
= 863 5
imp 864 89
all 865
imp 866 89
imp 867 769
imp 862 868
v n9
* 534 870
+ 871 1
= 872 17
imp 873 89
all 874
imp 875 89
= 872 5
imp 877 89
all 878
imp 879 89
imp 103 880
imp 876 881
all 882
* 507 350
spec 120 508 503
spec 883 884 885
spec 869 107 886
= 508 884
= 514 1
imp 889 769
spec 105 508 503
spec 890 884 891
= 1 848
* 1 513
= 660 894
spec 66 507 503
spec 895 350 896
refl 884
law 898
subst 893 884 508 897 899
mp 888 892 900
mp 857 887 901
= 123 122
imp 903 89
all 904
imp 905 89
= 863 350
imp 907 89
all 908
imp 909 89
+ 350 1
= 911 5
imp 912 89
all 913
imp 914 89
imp 915 867
imp 910 916
* 870 534
+ 918 1
= 919 17
imp 920 89
all 921
imp 922 89
= 919 5
imp 924 89
all 925
imp 926 89
imp 103 927
imp 923 928
all 929
spec 120 884 503
spec 930 107 931
spec 917 107 932
imp 734 853
imp 853 734
imp 935 89
imp 934 936
imp 653 251
* 513 107
+ 939 1
= 940 122
imp 941 89
imp 677 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 659 947
imp 948 89
imp 938 949
imp 950 89
imp 684 484
= 7 870
imp 953 89
all 954
imp 955 89
* 534 122
+ 957 1
= 958 350
imp 959 89
imp 956 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 690 965
imp 966 89
imp 952 967
imp 968 89
= 8 122
imp 970 89
all 971
imp 972 89
* 534 5
+ 974 1
= 975 350
imp 976 89
all 977
imp 978 89
imp 973 979
imp 979 973
imp 981 89
imp 980 982
imp 983 89
imp 969 984
imp 690 985
= 202 870
imp 987 89
all 988
imp 989 89
= 534 0
imp 991 252
v n10
= 7 993
imp 994 89
all 995
imp 996 89
* 870 17
+ 998 1
= 999 507
imp 1000 89
imp 997 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 990 1006
imp 1007 89
imp 992 1008
imp 1009 89
* 870 5
+ 1011 1
= 1012 507
imp 1013 89
all 1014
imp 1015 89
imp 190 1016
imp 1016 190
imp 1018 89
imp 1017 1019
imp 1020 89
imp 1010 1021
imp 990 1022
all 1023
= 263 513
imp 1025 89
imp 261 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 257 1031
imp 1032 89
imp 253 1033
imp 1034 89
= 450 513
imp 1036 89
all 1037
imp 1038 89
imp 190 1039
imp 1039 190
imp 1041 89
imp 1040 1042
imp 1043 89
imp 1035 1044
imp 257 1045
all 1046
all 1047
spec 464 107 503
spec 1048 507 1049
spec 1024 17 1050
spec 986 350 1051
mp 659 1052 838
mp 951 1053 503
mp 934 503 503
intro 1055
intro 1056
mp 937 1054 1057
intro 1058
dne 1059
mp 734 1060 503
mp 853 933 1061
= 107 107
= 122 1
imp 1064 915
spec 105 107 503
spec 1065 107 1066
refl 107
law 1068
mp 1063 1067 1069
mp 906 1062 1070
mp 853 902 1071
mp 754 847 1072
mp 748 749 1073
intro 1074
mp 735 744 1075
mp 629 503 1076
imp 653 482
* 513 350
+ 1079 1
= 1080 534
imp 1081 89
imp 677 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 659 1087
imp 1088 89
imp 1078 1089
imp 1090 89
= 644 0
imp 653 1092
+ 579 107
* 513 1094
+ 1095 1
= 1096 534
imp 1097 89
imp 677 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 659 1103
imp 1104 89
imp 1093 1105
imp 1106 89
= 1094 0
imp 684 1108
+ 939 122
* 534 1110
+ 1111 1
= 1112 870
imp 1113 89
imp 956 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 690 1119
imp 1120 89
imp 1109 1121
imp 1122 89
imp 684 177
= 975 870
imp 1125 89
imp 956 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 690 1131
imp 1132 89
imp 1124 1133
imp 1134 89
= 1094 1
imp 1135 1136
imp 1123 1137
= 999 993
imp 1139 89
imp 997 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 990 1145
imp 1146 89
imp 992 1147
imp 1148 89
imp 991 177
= 1012 993
imp 1151 89
imp 997 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 990 1157
imp 1158 89
imp 1150 1159
imp 1160 89
imp 1161 99
imp 1149 1162
all 1163
v n11
= 263 1165
imp 1166 89
imp 261 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 257 1172
imp 1173 89
imp 253 1174
imp 1175 89
= 450 1165
imp 1177 89
imp 261 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 257 1183
imp 1184 89
imp 466 1185
imp 1186 89
imp 1187 99
imp 1176 1188
all 1189
all 1190
spec 480 513 503
spec 1191 507 1192
spec 1164 644 1193
spec 1138 122 1194
* 507 644
+ 1196 1
= 1197 513
imp 1198 89
imp 578 1199
imp 1200 89
imp 1100 1123
imp 1128 1149
all 1203
= 237 993
imp 1205 89
imp 236 1206
imp 1207 89
imp 1208 1176
all 1209
all 1210
spec 278 513 503
spec 1211 507 1212
spec 1204 644 1213
spec 1202 1 1214
mp 578 503 503
+ 1095 5
= 1217 1
+ 519 580
* 514 17
+ 939 5
+ 1220 1221
= 1222 1
+ 519 107
imp 810 89
imp 804 252
= 7 760
imp 1227 89
all 1228
imp 1229 89
+ 1220 1
= 1231 534
imp 1232 89
imp 1230 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 803 1238
imp 1239 89
imp 1226 1240
imp 1241 89
= 514 0
imp 1243 251
= 202 760
imp 1245 89
all 1246
imp 1247 89
= 7 871
imp 1249 89
all 1250
imp 1251 89
* 760 107
+ 1253 1
= 1254 870
imp 1255 89
imp 1252 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1248 1261
imp 1262 89
imp 1244 1263
imp 1264 89
= 1 534
imp 1243 1266
* 760 1
+ 1268 5
= 1269 870
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1230 1274
imp 1275 89
imp 1248 1276
imp 1277 89
imp 1267 1278
imp 1279 89
imp 1280 1232
imp 1265 1281
= 760 0
imp 1283 252
= 202 871
imp 1285 89
all 1286
imp 1287 89
* 870 993
= 7 1289
imp 1290 89
all 1291
imp 1292 89
* 871 17
+ 1294 1
= 1295 993
imp 1296 89
imp 1293 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1288 1302
imp 1303 89
imp 1284 1304
imp 1305 89
= 1 870
imp 1283 1307
* 871 1
+ 1309 5
= 1310 993
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1252 1315
imp 1316 89
imp 1288 1317
imp 1318 89
imp 1308 1319
imp 1320 89
* 760 5
+ 1322 1
= 1323 870
imp 1321 1324
imp 1306 1325
all 1326
= 1 993
imp 251 1328
= 297 1165
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 236 1334
imp 1335 89
imp 257 1336
imp 1337 89
imp 1329 1338
imp 1339 89
imp 1340 1205
imp 1176 1341
all 1342
all 1343
spec 416 513 503
spec 1344 508 1345
spec 1327 5 1346
spec 1282 107 1347
mp 1242 1348 503
mp 1225 1349 503
= 1222 1231
refl 1219
law 1352
subst 1351 580 107 503 1353
subst 1223 1224 513 1350 1354
* 5 508
* 17 507
+ 1356 1357
+ 1 1358
= 1 1222
+ 1 1357
+ 1356 1361
* 17 514
+ 1363 8
+ 1363 1
+ 5 1365
= 1364 1366
* 107 760
+ 1368 8
+ 1368 1
+ 5 1370
= 1369 1371
all 1372
spec 34 1356 503
spec 1373 1 1374
spec 1367 1357 1375
+ 1356 580
+ 1363 1221
= 1378 1365
= 1221 1
+ 1357 1
* 107 513
+ 1382 1
+ 1 1382
= 1383 1384
spec 15 1357 503
spec 1385 1 1386
= 1221 13
spec 895 17 896
refl 580
law 1390
subst 1388 579 1357 1389 1391
subst 1380 1381 1361 1387 1392
refl 1377
law 1394
subst 1379 580 1361 1393 1395
+ 1 1221
= 1222 1397
= 1220 1
* 5 507
* 350 1400
* 17 513
* 507 1402
= 1403 1
* 5 350
* 1405 507
* 1357 1
* 17 630
= 1407 1408
* 143 1
* 107 59
= 1410 1411
all 1412
spec 86 5 503
spec 1413 350 1414
spec 1409 507 1415
* 643 507
* 579 513
= 1418 894
* 1 507
= 630 1420
spec 66 350 503
spec 1421 5 1422
refl 1417
law 1424
subst 1419 643 1405 1423 1425
= 1 1418
* 579 1
* 507 70
= 1428 1429
* 678 1
* 513 59
= 1431 1432
all 1433
spec 86 350 503
spec 1434 5 1435
spec 1430 507 1436
subst 1427 1417 1401 1437 1425
subst 1404 1417 1406 1426 1438
subst 1404 1406 1356 1416 1439
* 507 5
* 350 1441
* 513 17
* 507 1443
= 1444 630
spec 895 5 896
refl 1442
law 1447
subst 1445 1441 1400 1446 1448
* 507 660
= 792 1450
spec 1434 507 1435
spec 1451 5 1452
subst 1399 1442 1401 1449 1453
subst 1399 1401 1356 1440 1454
subst 1398 519 1356 1455 1353
subst 1223 1377 1362 1396 1456
subst 1223 1362 1359 1376 1457
subst 1360 1219 1359 1458 1353
+ 1358 1
+ 1363 1382
+ 1461 5
= 1462 1
+ 1356 1381
+ 1382 5
+ 1363 1465
= 1466 1365
refl 1464
law 1468
subst 1467 1381 1361 1387 1469
+ 1461 1
+ 1363 1383
= 1471 1472
+ 1368 5
+ 1474 1
= 1475 1369
all 1476
spec 23 1356 503
spec 1477 1357 1478
spec 1473 1 1479
subst 1463 1464 1362 1470 1480
subst 1463 1362 1359 1376 1481
= 1217 13
= 1095 1
+ 1405 17
* 507 1485
+ 1357 107
* 513 1487
= 1488 1
* 507 1405
+ 1490 579
* 513 1357
+ 1492 939
= 1493 1
+ 1356 579
+ 1363 939
= 1496 1365
refl 1495
law 1498
subst 1497 579 1357 1389 1499
+ 1 939
= 1493 1501
= 1492 1
* 5 884
* 17 848
= 1505 70
refl 1504
law 1507
subst 1506 884 508 897 1508
* 1400 350
* 1402 1
* 17 660
= 1511 1512
spec 1413 507 1414
spec 1513 350 1514
* 1441 350
* 1443 507
= 1517 1420
refl 1516
law 1519
subst 1518 1441 1400 1446 1520
= 1 1517
* 1443 1
* 513 70
= 1523 1524
* 974 1
* 534 59
= 1526 1527
all 1528
spec 86 507 503
spec 1529 5 1530
spec 1525 350 1531
subst 1522 1516 1490 1532 1520
subst 1503 1516 1510 1521 1533
subst 1503 1510 1504 1515 1534
subst 1503 1504 1356 1509 1535
refl 1491
law 1537
subst 1502 1490 1356 1536 1538
subst 1494 1495 1358 1500 1539
* 513 1381
+ 1492 660
= 1541 1542
* 534 8
+ 974 691
= 1544 1545
all 1546
spec 74 507 503
spec 1547 1405 1548
spec 1543 17 1549
subst 1489 1491 1358 1540 1550
= 1095 660
+ 1 107
= 1094 1553
refl 644
law 1555
subst 1554 643 1405 1423 1556
refl 1196
law 1558
subst 1552 644 1485 1557 1559
subst 1484 1486 1358 1551 1560
refl 1197
law 1562
subst 1483 1196 1358 1561 1563
subst 1218 1460 1359 1482 1564
subst 1218 1359 1219 1459 1565
subst 1218 1219 513 1355 1566
mp 1198 1216 1567
intro 1568
mp 1201 1215 1569
mp 1107 1195 1570
mp 1091 1571 503
mp 645 1077 1572
intro 1573
mp 648 729 1574
intro 1575
mp 581 503 503
intro 1577
intro 1578
mp 583 503 1579
intro 1580
dne 1581
mp 581 1576 1582
intro 1583
intro 1216
intro 1585
mp 583 503 1586
intro 1587
dne 1588
mp 578 1584 1589
intro 1590
mp 584 1591 503
mp 642 503 1592
intro 1593
gen 1594
mp 586 623 1595
intro 1596
dne 1597
mp 574 503 1598
intro 1599
gen 1600
mp 533 551 1601
intro 1602
dne 1603
mp 502 503 1604
intro 1605
imp 482 99
= 563 5
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 561 1612
imp 1613 89
imp 557 1614
imp 1615 89
imp 1607 1616
imp 1617 89
imp 482 251
= 7 507
imp 1620 89
all 1621
imp 1622 89
* 350 107
+ 1624 1
= 1625 507
imp 1626 89
imp 1623 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 557 1632
imp 1633 89
imp 1619 1634
mp 1619 503 503
intro 1636
intro 1637
mp 1635 503 1638
intro 1639
dne 1640
mp 482 1641 503
refl 17
law 1643
subst 294 17 0 1642 1644
imp 482 177
+ 562 5
= 1647 0
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 385 1652
imp 1653 89
imp 557 1654
imp 1655 89
imp 1646 1656
imp 1657 89
= 1 5
+ 643 1
= 1660 17
imp 1661 89
imp 1623 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 557 1667
imp 1668 89
imp 1646 1669
mp 1646 503 503
intro 1671
intro 1672
mp 1670 503 1673
intro 1674
dne 1675
mp 482 1676 503
refl 1
law 1678
subst 1659 1 0 1677 1679
* 107 0
+ 1681 0
= 1682 0
imp 1683 89
imp 489 1684
imp 1685 89
* 122 0
+ 1687 1
= 1688 0
imp 1689 89
imp 385 1690
imp 1691 89
imp 1692 1658
= 1660 0
imp 1694 89
imp 1623 1695
imp 1696 89
imp 591 177
+ 630 5
= 1699 0
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1623 1704
imp 1705 89
imp 590 1706
imp 1707 89
imp 1698 1708
imp 1709 89
imp 1697 1710
all 1711
= 237 0
imp 1713 89
imp 236 1714
imp 1715 89
= 297 0
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 236 1721
imp 1722 89
imp 257 1723
imp 1724 89
imp 466 1725
imp 1726 89
imp 1716 1727
all 1728
all 1729
spec 312 0 503
spec 1730 107 1731
spec 1712 0 1732
spec 1693 0 1733
mp 489 503 503
+ 1687 0
= 1736 1
+ 0 0
add0 0
law 1739
+ 1 0
= 1736 1741
mul0 107
law 1743
refl 1682
law 1745
subst 1742 1681 0 1744 1746
subst 1737 1738 0 1740 1747
mp 1683 1735 1748
intro 1749
mp 1686 1734 1750
subst 1658 0 1 1680 1751
subst 1618 0 17 1645 1752
mp 502 503 1753
intro 1754
mp 483 1606 1755
intro 1756
dne 1757
intro 1758
intro 1759
intro 1760
intro 1761
gen 1762
gen 1763
gen 1764
gen 1765
gen 1766
gen 1767
intro 1768
imp 251 89
mp 271 503 503
intro 1771
intro 1772
mp 273 503 1773
intro 1774
dne 1775
= 0 17
imp 1777 89
= 2 107
imp 1779 89
all 1780
imp 1781 89
spec 612 17 613
spec 97 17 503
mp 1782 1783 1784
subst 177 0 17 503 618
mp 251 503 1786
intro 1787
mp 1778 1785 1788
mp 257 1776 1789
= 142 350
imp 1791 89
imp 385 1792
imp 1793 89
imp 1794 89
all 1795
imp 484 252
imp 1796 89
imp 489 1798
imp 1799 89
imp 1797 1800
mp 1799 503 503
intro 1802
intro 1803
mp 1801 503 1804
intro 1805
dne 1806
= 0 107
imp 1808 89
= 2 122
imp 1810 89
all 1811
imp 1812 89
spec 612 107 613
spec 97 107 503
mp 1813 1814 1815
subst 177 0 107 503 618
mp 484 503 1817
intro 1818
mp 1809 1816 1819
mp 489 1807 1820
= 107 17
imp 1822 173
+ 376 5
= 1824 350
imp 1825 89
imp 561 1826
imp 1827 89
* 350 122
+ 1829 17
= 1830 507
imp 1831 89
imp 629 1832
imp 1833 89
= 122 107
imp 1835 394
imp 1836 89
imp 1629 1837
imp 1834 1838
= 349 513
imp 1840 89
all 1841
imp 1842 89
+ 884 107
= 1844 513
imp 1845 89
imp 1843 1846
imp 1847 89
+ 1441 1
= 1849 513
imp 1850 89
imp 578 1851
imp 1852 89
= 350 5
= 107 1
imp 1855 89
imp 1854 1856
imp 1857 89
imp 1853 1858
imp 1848 1859
all 1860
= 371 534
imp 1862 89
all 1863
imp 1864 89
+ 848 17
= 1866 534
imp 1867 89
imp 1865 1868
imp 1869 89
= 679 534
imp 1871 89
imp 677 1872
imp 1873 89
= 507 5
imp 1875 394
imp 1876 89
imp 1874 1877
imp 1870 1878
all 1879
all 1880
= 371 870
imp 1882 89
all 1883
imp 1884 89
* 534 107
+ 1886 17
= 1887 870
imp 1888 89
imp 1885 1889
imp 1890 89
imp 1128 396
imp 1891 1892
all 1893
all 1894
all 1895
= 377 993
imp 1897 89
imp 375 1898
imp 1899 89
= 387 993
imp 1901 89
imp 385 1902
imp 1903 89
imp 1904 396
imp 1900 1905
all 1906
all 1907
all 1908
all 1909
spec 403 350 503
spec 1910 122 1911
spec 1896 107 1912
spec 1881 5 1913
spec 1861 17 1914
spec 1839 1 1915
mp 1828 1916 503
mp 1794 1917 503
mp 1822 503 503
intro 1919
intro 1920
mp 1823 1918 1921
intro 1922
dne 1923
intro 1924
mp 1791 503 503
intro 1926
intro 1927
mp 1793 503 1928
intro 1929
dne 1930
mp 1791 1925 1931
intro 1932
mp 385 503 503
intro 1934
intro 1935
mp 1793 503 1936
intro 1937
dne 1938
mp 385 1933 1939
intro 1940
mp 1794 1941 503
mp 1822 503 1942
intro 1943
gen 1944
mp 1796 1821 1945
intro 1946
dne 1947
intro 1948
mp 264 503 503
intro 1950
intro 1951
mp 266 503 1952
intro 1953
dne 1954
mp 264 1949 1955
intro 1956
mp 261 503 503
intro 1958
intro 1959
mp 266 503 1960
intro 1961
dne 1962
mp 261 1957 1963
intro 1964
mp 267 1965 503
mp 37 503 1966
intro 1967
gen 1968
mp 269 1790 1969
intro 1970
dne 1971
mp 99 503 1972
intro 1973
mp 466 503 503
intro 1975
intro 1976
mp 474 503 1977
intro 1978
dne 1979
mp 251 1980 503
subst 1659 1 0 1981 1679
mp 253 503 503
intro 1983
intro 1984
mp 273 503 1985
intro 1986
dne 1987
mp 251 1988 503
subst 393 0 1 1982 1989
mp 99 503 1990
intro 1991
mp 1770 1974 1992
intro 1993
dne 1994
intro 1995
intro 1996
gen 1997
gen 1998
gen 1999
gen 2000
mp 481 1769 2001
intro 2002
all 265
imp 2004 89
= 450 262
imp 2006 89
all 2007
imp 2008 89
= 142 376
imp 2010 89
all 2011
imp 2012 89
+ 376 1
= 2014 5
imp 2015 89
all 2016
imp 2017 89
= 142 5
imp 2019 89
all 2020
imp 2021 89
imp 2018 2022
imp 2013 2023
= 1625 17
imp 2025 89
all 2026
imp 2027 89
= 1625 5
imp 2029 89
all 2030
imp 2031 89
imp 103 2032
imp 2028 2033
all 2034
spec 120 70 503
spec 2035 69 2036
spec 2024 107 2037
= 108 107
imp 2039 89
all 2040
imp 2041 89
= 142 386
imp 2043 89
all 2044
imp 2045 89
imp 103 2046
imp 906 2047
= 911 350
imp 2049 89
all 2050
imp 2051 89
* 350 17
+ 2053 1
= 2054 643
imp 2055 89
all 2056
imp 2057 89
imp 103 2058
imp 2052 2059
all 2060
= 580 143
imp 2062 89
all 2063
imp 2064 89
imp 103 2065
imp 734 2066
all 2067
all 2068
spec 152 17 503
spec 2069 17 2070
spec 2061 1 2071
spec 2048 5 2072
spec 92 17 503
mp 2042 2073 2074
mp 190 2075 503
mp 2009 2038 2076
imp 484 177
imp 391 89
all 2079
imp 2080 89
imp 489 2081
imp 2082 89
imp 2078 2083
imp 2084 89
all 389
imp 2086 89
imp 2085 2087
= 237 507
imp 2089 89
imp 236 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 284 2095
imp 2096 89
imp 280 2097
imp 2098 89
all 2090
imp 2100 89
imp 2099 2101
all 2102
spec 422 107 503
spec 2103 17 2104
spec 2088 5 2105
mp 274 2106 503
mp 2005 2077 2107
intro 2108
mp 455 503 2109
= 349 143
imp 2111 89
all 2112
imp 2113 89
= 759 141
imp 2115 89
all 2116
imp 2117 89
imp 2022 773
imp 2118 2119
spec 788 70 789
spec 2120 107 2121
* 107 154
+ 2123 1
= 2124 143
imp 2125 89
all 2126
imp 2127 89
= 349 2123
imp 2129 89
all 2130
imp 2131 89
* 122 214
= 759 2133
imp 2134 89
all 2135
imp 2136 89
+ 2133 1
= 2138 5
imp 2139 89
all 2140
imp 2141 89
imp 2142 773
imp 2137 2143
spec 788 440 789
spec 2144 70 2145
* 122 6
= 759 2147
imp 2148 89
all 2149
imp 2150 89
imp 2085 2151
imp 489 2152
= 777 440
imp 2154 89
all 2155
imp 2156 89
imp 2099 2157
imp 284 2158
all 2159
spec 448 107 503
spec 2160 17 2161
spec 2153 5 2162
mp 257 2163 503
mp 274 2164 503
mp 2132 2146 2165
= 371 5
imp 2167 89
all 2168
imp 2169 89
= 2138 386
imp 2171 89
all 2172
imp 2173 89
imp 2170 2174
imp 906 2175
spec 2061 6 2071
spec 2176 1 2177
mp 2042 2178 2074
imp 190 89
spec 319 1 503
spec 318 5 2181
mp 2180 2182 503
mp 172 2179 2183
mp 2128 2166 2184
mp 2114 2122 2185
mp 454 2186 503
mp 748 749 2187
intro 2188
dne 2189
intro 2190
mp 456 2110 2191
intro 2192
intro 2193
intro 2194
gen 2195
gen 2196
gen 2197
gen 2198
mp 465 2003 2199
intro 2200
mp 285 503 503
intro 2202
intro 2203
mp 287 503 2204
intro 2205
dne 2206
mp 284 2207 503
+ 5 262
s 2209
+ 2210 1
= 2211 2123
imp 2212 89
all 2213
imp 2214 89
= 349 2210
imp 2216 89
all 2217
imp 2218 89
+ 17 376
s 2220
= 759 2221
imp 2222 89
all 2223
imp 2224 89
+ 2221 1
= 2226 5
imp 2227 89
all 2228
imp 2229 89
imp 2230 773
imp 2225 2231
+ 1 69
s 2233
spec 788 2234 789
spec 2232 440 2235
= 214 2234
= 348 1
imp 2238 773
spec 105 214 503
spec 2239 2234 2240
= 348 179
+ 262 5
= 2243 1
* 5 17
+ 1 2245
= 1 2209
= 2209 8
* 1 107
= 296 2249
spec 66 17 503
spec 2250 5 2251
refl 2233
law 2253
subst 2248 69 2245 2252 2254
subst 2247 2233 2246 2255 2254
+ 2245 1
* 17 107
+ 2258 1
+ 1 2258
= 2259 2260
spec 15 2245 503
spec 2261 1 2262
= 2243 13
refl 237
law 2265
subst 2264 69 2245 2252 2266
subst 2244 2257 2246 2263 2267
subst 2244 2246 2233 2256 2268
= 1 2243
subst 2270 237 107 503 2266
subst 1064 237 2233 2269 2271
refl 214
law 2273
subst 2242 107 2233 2272 2274
mp 2237 2241 2275
mp 2219 2236 2276
+ 107 262
+ 2278 1
= 2279 2123
imp 2280 89
all 2281
imp 2282 89
= 2211 2278
imp 2284 89
all 2285
imp 2286 89
+ 122 376
= 2226 2288
imp 2289 89
all 2290
imp 2291 89
+ 2288 1
= 2293 5
imp 2294 89
all 2295
imp 2296 89
imp 2297 2230
imp 2292 2298
+ 107 1829
s 2300
+ 2301 1
= 2302 17
imp 2303 89
all 2304
imp 2305 89
= 2302 5
imp 2307 89
all 2308
imp 2309 89
imp 103 2310
imp 2306 2311
all 2312
+ 17 69
spec 120 2234 503
spec 2313 2314 2315
spec 2299 440 2316
= 263 262
imp 2318 89
all 2319
imp 2320 89
= 155 122
imp 2322 89
all 2323
imp 2324 89
+ 122 5
= 2226 2326
imp 2327 89
all 2328
imp 2329 89
imp 2018 2330
imp 2325 2331
+ 107 17
s 2333
+ 2334 1
+ 350 5
= 2335 2336
imp 2337 89
all 2338
imp 2339 89
imp 103 2340
imp 375 2341
all 2342
spec 438 1 503
spec 437 17 2344
spec 2343 69 2345
spec 2332 69 2346
mp 236 2347 503
spec 92 69 503
mp 2321 2348 2349
mp 2287 2317 2350
= 2314 440
= 2278 1
imp 2353 2297
spec 105 2314 503
spec 2354 440 2355
+ 2245 17
= 1 2123
= 2123 1
+ 51 5
* 17 2360
+ 51 17
* 107 2362
= 2363 1
+ 17 2245
= 108 1553
spec 15 17 503
spec 2366 2245 2367
* 17 51
+ 2369 69
* 107 51
+ 2371 262
= 2372 1
= 2278 108
refl 2314
law 2375
subst 2374 69 2245 2252 2376
+ 1 262
= 2372 2378
spec 53 17 503
refl 2370
law 2381
subst 2379 2369 17 2380 2382
subst 2373 2314 2365 2377 2383
* 107 202
+ 2371 296
= 2385 2386
* 122 8
+ 386 490
= 2388 2389
all 2390
spec 74 17 503
spec 2391 51 2392
spec 2387 5 2393
subst 2364 2370 2365 2384 2394
subst 2364 2365 2357 2368 2395
= 2123 296
= 154 1
+ 5 51
= 25 42
spec 15 5 503
spec 2400 51 2401
+ 17 51
= 1 2403
= 2403 1
+ 5 0
s 2406
+ 17 0
s 2408
= 2409 179
add0 5
law 2411
refl 2407
law 2413
subst 2410 2406 5 2412 2414
addS 5 0
law 2416
subst 2405 2407 6 2415 2417
refl 2399
law 2419
subst 2404 2399 6 2418 2420
subst 2398 2399 2360 2402 2421
refl 440
law 2423
subst 2397 6 2360 2422 2424
subst 2359 2361 2357 2396 2425
subst 2358 440 2357 2426 2424
subst 2353 2365 2357 2368 2377
subst 2353 2357 440 2427 2428
mp 2352 2356 2429
mp 2283 2351 2430
mp 2215 2277 2431
intro 2432
mp 238 503 503
intro 2434
intro 2435
mp 240 503 2436
intro 2437
dne 2438
mp 238 2433 2439
intro 2440
mp 236 503 503
intro 2442
intro 2443
mp 240 503 2444
intro 2445
dne 2446
mp 236 2441 2447
intro 2448
mp 241 2449 503
mp 2132 503 2450
intro 2451
gen 2452
mp 243 2208 2453
intro 2454
dne 2455
intro 2456
intro 2457
gen 2458
gen 2459
gen 2460
mp 449 2201 2461
intro 2462
+ 348 17
+ 2464 1
= 2465 130
imp 2466 89
all 2467
imp 2468 89
= 429 2464
imp 2470 89
all 2471
imp 2472 89
+ 350 107
s 2474
+ 2475 1
+ 351 107
= 2476 2477
imp 2478 89
all 2479
imp 2480 89
+ 2477 1
= 2482 5
imp 2483 89
all 2484
imp 2485 89
= 2476 5
imp 2487 89
all 2488
imp 2489 89
imp 2486 2490
imp 2481 2491
+ 507 122
s 2493
+ 2494 1
= 2495 17
imp 2496 89
all 2497
imp 2498 89
= 2495 5
imp 2500 89
all 2501
imp 2502 89
imp 103 2503
imp 2499 2504
all 2505
+ 214 5
s 130
spec 120 2508 503
spec 2506 2507 2509
spec 2492 25 2510
= 2508 2507
= 428 1
imp 2513 2490
spec 105 2508 503
spec 2514 2507 2515
= 1 2464
s 123
= 349 2518
spec 11 107 503
spec 2519 5 2520
refl 2507
law 2522
subst 2517 2507 2508 2521 2523
mp 2512 2516 2524
mp 2473 2511 2525
= 759 122
imp 2527 89
all 2528
imp 2529 89
= 2482 2326
imp 2531 89
all 2532
imp 2533 89
imp 116 2534
imp 2530 2535
= 777 350
imp 2537 89
all 2538
imp 2539 89
+ 776 17
+ 2541 1
= 2542 2336
imp 2543 89
all 2544
imp 2545 89
imp 103 2546
imp 2540 2547
all 2548
s 513
+ 2550 1
= 2551 107
imp 2552 89
all 2553
imp 2554 89
+ 2550 17
+ 2556 1
= 2557 130
imp 2558 89
all 2559
imp 2560 89
imp 103 2561
imp 2555 2562
all 2563
all 2564
spec 139 214 503
spec 2565 17 2566
spec 2549 5 2567
spec 2536 1 2568
mp 427 2569 503
mp 103 2570 503
mp 2469 2526 2571
intro 2572
intro 2573
gen 2574
gen 2575
gen 2576
gen 2577
mp 439 2463 2578
intro 2579
imp 308 89
all 2581
= 1 122
imp 252 2583
= 331 350
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 317 2589
imp 2590 89
imp 284 2591
imp 2592 89
imp 2584 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
spec 346 17 503
spec 2598 5 2599
spec 265 1 503
imp 484 251
= 2014 350
imp 2603 89
imp 385 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 489 2609
imp 2610 89
imp 2602 2611
imp 2612 89
imp 484 2583
= 491 350
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 261 2619
imp 2620 89
imp 489 2621
imp 2622 89
imp 2614 2623
imp 2624 89
imp 2625 264
imp 2613 2626
imp 482 252
= 2054 507
imp 2629 89
imp 1623 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 557 2635
imp 2636 89
imp 2628 2637
imp 2638 89
imp 482 654
= 1647 507
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 385 2645
imp 2646 89
imp 557 2647
imp 2648 89
imp 2640 2649
imp 2650 89
imp 2651 388
imp 2639 2652
all 2653
imp 251 685
= 297 513
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 236 2660
imp 2661 89
imp 257 2662
imp 2663 89
imp 2655 2664
imp 2665 89
imp 2666 2089
imp 1035 2667
all 2668
all 2669
spec 416 107 503
spec 2670 17 2671
spec 2654 5 2672
spec 2627 1 2673
mp 274 2674 503
mp 308 2675 503
mp 238 2601 2676
intro 2677
mp 2005 503 2678
intro 2679
gen 2680
mp 2582 2600 2681
intro 2682
dne 2683
intro 2684
gen 2685
gen 2686
gen 2687
mp 423 2580 2688
intro 2689
imp 2625 267
imp 2613 2691
imp 489 2692
imp 2651 391
imp 2639 2694
imp 557 2695
all 2696
imp 2666 2092
imp 1035 2698
imp 257 2699
all 2700
all 2701
spec 410 107 503
spec 2702 17 2703
spec 2697 5 2704
spec 2693 1 2705
mp 257 2706 1789
mp 274 2707 503
mp 308 2708 503
mp 240 2709 2436
intro 2710
dne 2711
mp 238 503 2712
intro 2713
mp 295 503 503
intro 2715
intro 2716
mp 307 503 2717
intro 2718
dne 2719
mp 251 2720 503
spec 3 1 503
= 262 1
* 0 5
spec 49 5 503
* 1 17
= 262 2726
refl 69
law 2728
subst 2727 17 0 503 2729
subst 2723 2724 0 2725 2730
subst 2264 69 0 2731 2266
subst 2244 2 1 2722 2732
subst 2244 1 107 2721 2733
mp 238 503 2734
intro 2735
mp 1770 2714 2736
intro 2737
dne 2738
intro 2739
intro 2740
gen 2741
gen 2742
gen 2743
gen 2744
mp 417 2690 2745
intro 2746
mp 257 1776 503
= 2243 122
imp 2749 89
imp 2325 2750
imp 2751 89
+ 490 17
= 2753 350
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2325 2758
imp 2759 89
imp 375 2755
imp 2761 89
+ 1829 1
= 2763 507
imp 2764 89
imp 1623 2765
imp 2766 89
= 5 17
imp 2768 89
imp 1855 2769
= 1660 507
imp 2771 89
imp 1623 2772
imp 2773 89
= 122 5
imp 2775 394
imp 2776 89
imp 2774 2777
imp 1834 2778
spec 1861 1 1914
spec 2779 17 2780
mp 1828 2781 503
mp 2762 2782 503
mp 2768 503 503
intro 2784
intro 2785
mp 2770 2783 2786
intro 2787
dne 2788
subst 2767 5 17 2789 503
intro 2790
mp 375 503 503
mp 2754 2792 503
intro 2793
mp 2762 2791 2794
mp 381 503 2795
intro 2796
gen 2797
mp 2756 503 2798
intro 2799
dne 2800
intro 2801
mp 2757 503 503
intro 2803
intro 2804
mp 2759 503 2805
intro 2806
dne 2807
mp 2757 2802 2808
intro 2809
mp 2325 503 503
intro 2811
intro 2812
mp 2759 503 2813
intro 2814
dne 2815
mp 2325 2810 2816
intro 2817
= 5 122
imp 484 2819
imp 489 2760
imp 2821 89
imp 2820 2822
mp 2821 503 503
intro 2824
intro 2825
mp 2823 503 2826
intro 2827
dne 2828
mp 489 2829 503
mp 2760 2818 2830
intro 2831
mp 264 2832 1955
intro 2833
mp 261 2834 1963
intro 2835
mp 267 2836 503
mp 2752 503 2837
intro 2838
gen 2839
mp 269 2748 2840
intro 2841
dne 2842
intro 2843
intro 2844
intro 2845
gen 2846
gen 2847
gen 2848
gen 2849
mp 411 2747 2850
intro 2851
= 350 179
imp 2853 89
all 2854
spec 207 122 503
= 202 214
imp 2857 89
all 2858
imp 2859 89
= 202 348
imp 2861 89
all 2862
imp 2863 89
= 349 5
imp 2865 89
all 2866
imp 2867 89
imp 2868 206
imp 2864 2869
imp 103 206
imp 284 2871
all 2872
spec 120 51 503
spec 2873 154 2874
spec 2870 122 2875
imp 97 212
spec 161 0 503
spec 2877 17 2878
mp 1782 2879 1784
mp 2860 2876 2880
intro 2792
intro 2882
mp 380 503 2883
intro 2884
dne 2885
mp 375 2881 2886
mp 557 2856 2887
= 122 17
imp 392 89
imp 2889 2890
imp 2891 89
= 349 6
imp 2893 89
all 2894
imp 2895 89
* 179 122
+ 2897 107
= 2898 507
imp 2899 89
imp 2896 2900
imp 2901 89
* 179 17
+ 2903 5
= 2904 507
imp 2905 89
imp 159 2906
imp 2907 89
= 108 350
imp 2909 89
all 2910
imp 2911 89
= 911 107
imp 2913 89
all 2914
imp 2915 89
= 730 5
imp 2917 89
all 2918
imp 2919 89
= 8 507
imp 2921 89
all 2922
imp 2923 89
= 350 1
imp 2924 2925
imp 2920 2926
spec 200 122 503
spec 2927 17 2928
= 371 154
imp 2930 89
all 2931
imp 2932 89
* 6 107
+ 2934 17
= 2935 513
+ 58 122
= 2937 513
imp 2938 973
imp 2936 2939
imp 2933 2940
= 349 214
imp 2942 89
all 2943
imp 2944 89
* 154 5
+ 2946 107
= 2947 534
* 154 1
+ 2949 350
= 2950 534
imp 2951 190
imp 2948 2952
imp 2945 2953
all 2954
= 759 348
imp 2956 89
all 2957
imp 2958 89
* 214 5
+ 2960 122
= 2961 870
+ 219 17
= 2963 870
imp 2964 190
imp 2962 2965
imp 2959 2966
all 2967
all 2968
= 357 993
= 360 993
imp 2971 190
imp 2970 2972
imp 355 2973
all 2974
all 2975
all 2976
= 357 1165
= 360 1165
imp 2979 190
imp 2978 2980
imp 355 2981
all 2982
all 2983
all 2984
all 2985
spec 369 507 503
spec 2986 1 2987
spec 2977 5 2988
spec 2969 107 2989
spec 2955 17 2990
spec 2941 122 2991
mp 159 2992 503
mp 2905 2993 503
mp 2899 2994 503
mp 2916 2929 2995
= 759 154
imp 2997 89
all 2998
imp 2999 89
* 6 350
+ 3001 122
= 3002 513
+ 58 17
= 3004 513
imp 3005 2924
imp 3003 3006
imp 3000 3007
= 777 214
imp 3009 89
all 3010
imp 3011 89
+ 2946 350
= 3013 534
+ 2949 107
= 3015 534
imp 3016 190
imp 3014 3017
imp 3012 3018
all 3019
= 2551 348
imp 3021 89
all 3022
imp 3023 89
+ 2960 507
= 3025 870
imp 3026 2965
imp 3024 3027
all 3028
all 3029
spec 2977 107 2988
spec 3030 5 3031
spec 3020 122 3032
spec 3008 17 3033
mp 2896 3034 503
mp 2899 3035 503
mp 2905 3036 503
mp 2912 2996 3037
mp 2889 503 3038
+ 2897 5
= 2898 3040
+ 1 122
= 3042 42
imp 3043 2889
+ 1 350
= 3045 13
imp 3046 1854
all 3047
spec 46 107 503
spec 3048 5 3049
spec 3044 2897 3050
= 3002 1
= 513 1
= 2935 3004
refl 122
law 3055
subst 654 122 17 3038 3056
refl 2904
law 3058
subst 3054 17 122 3057 3059
= 1 2935
subst 3061 2904 507 503 3059
subst 3053 2904 3040 3060 3062
subst 3052 507 3040 3063 503
mp 3041 3051 3064
mp 392 3039 3065
intro 3066
intro 3067
mp 2905 503 503
intro 3069
intro 3070
mp 2907 503 3071
intro 3072
dne 3073
mp 2905 3068 3074
intro 3075
mp 159 503 503
intro 3077
intro 3078
mp 2907 503 3079
intro 3080
dne 3081
mp 159 3076 3082
intro 3083
+ 2249 17
= 3085 513
imp 3086 89
imp 2170 3087
imp 3088 89
subst 3089 350 179 503 503
mp 2908 3084 3090
intro 3091
mp 2899 503 503
intro 3093
intro 3094
mp 2901 503 3095
intro 3096
dne 3097
mp 2899 3092 3098
intro 3099
mp 2896 503 503
intro 3101
intro 3102
mp 2901 503 3103
intro 3104
dne 3105
mp 2896 3100 3106
intro 3107
* 1 350
+ 3109 122
= 3110 513
imp 3111 89
imp 773 3112
imp 3113 89
subst 3114 350 179 503 503
mp 2902 3108 3115
mp 2892 503 3116
intro 3117
gen 3118
mp 2855 2888 3119
intro 3120
dne 3121
intro 3122
intro 3123
gen 3124
gen 3125
gen 3126
gen 3127
gen 3128
gen 3129
mp 404 2852 3130
intro 3131
* 351 17
+ 3133 122
s 3134
+ 3135 1
= 3136 3134
imp 3137 89
all 3138
imp 3139 89
spec 167 357 503
* 351 5
+ 3142 107
+ 3143 1
= 3144 3134
imp 3145 89
all 3146
imp 3147 89
= 3136 3143
imp 3149 89
all 3150
imp 3151 89
* 776 107
+ 3153 350
s 3154
+ 3155 1
* 776 17
+ 3157 122
= 3156 3158
imp 3159 89
all 3160
imp 3161 89
+ 3158 1
= 3163 5
imp 3164 89
all 3165
imp 3166 89
= 3156 5
imp 3168 89
all 3169
imp 3170 89
imp 3167 3171
imp 3162 3172
* 2550 122
+ 3174 507
s 3175
+ 3176 1
= 3177 17
imp 3178 89
all 3179
imp 3180 89
= 3177 5
imp 3182 89
all 3183
imp 3184 89
imp 103 3185
imp 3181 3186
all 3187
s 357
spec 120 3189 503
spec 3188 360 3190
spec 3173 357 3191
+ 3133 351
+ 3193 1
= 3194 3143
imp 3195 89
all 3196
imp 3197 89
= 3136 3193
imp 3199 89
all 3200
imp 3201 89
+ 3153 776
= 3156 3203
imp 3204 89
all 3205
imp 3206 89
+ 3203 1
= 3208 5
imp 3209 89
all 3210
imp 3211 89
imp 3212 3171
imp 3207 3213
+ 356 348
spec 3188 3215 3190
spec 3214 360 3216
+ 3133 348
+ 3218 1
= 3219 3193
imp 3220 89
all 3221
imp 3222 89
= 3136 3218
imp 3224 89
all 3225
imp 3226 89
+ 3153 351
= 3156 3228
imp 3229 89
all 3230
imp 3231 89
+ 3228 1
= 3233 5
imp 3234 89
all 3235
imp 3236 89
imp 3237 3171
imp 3232 3238
+ 356 214
spec 3188 3240 3190
spec 3239 3215 3241
= 3189 3240
= 3135 1
imp 3244 3171
spec 105 3189 503
spec 3245 3240 3246
= 1 3218
addS 356 107
law 3249
refl 3240
law 3251
subst 3248 3240 3189 3250 3252
mp 3243 3247 3253
mp 3227 3242 3254
+ 3133 1
= 3256 3133
imp 3257 89
all 3258
imp 3259 89
+ 3153 1
= 3261 3153
imp 3262 89
all 3263
imp 3264 89
+ 3153 5
= 3233 3266
imp 3267 89
all 3268
imp 3269 89
imp 773 3270
imp 3265 3271
+ 3174 1
= 3273 3174
imp 3274 89
all 3275
imp 3276 89
+ 3174 17
+ 3278 1
+ 3174 5
= 3279 3280
imp 3281 89
all 3282
imp 3283 89
imp 103 3284
imp 3277 3285
all 3286
s 534
* 3288 350
+ 3289 1
= 3290 107
imp 3291 89
all 3292
imp 3293 89
+ 3289 17
+ 3295 1
= 3296 130
imp 3297 89
all 3298
imp 3299 89
imp 103 3300
imp 3294 3301
all 3302
all 3303
spec 139 356 503
spec 3304 356 3305
spec 3287 214 3306
spec 3272 348 3307
spec 92 356 503
mp 3260 3308 3309
mp 355 3310 503
mp 3223 3255 3311
mp 3202 3217 3312
+ 3142 1
= 3314 3143
imp 3315 89
all 3316
imp 3317 89
= 3194 3142
imp 3319 89
all 3320
imp 3321 89
= 3208 3157
imp 3323 89
all 3324
imp 3325 89
+ 3157 1
= 3327 5
imp 3328 89
all 3329
imp 3330 89
imp 3331 3212
imp 3326 3332
+ 3174 2550
+ 3334 1
= 3335 17
imp 3336 89
all 3337
imp 3338 89
= 3335 5
imp 3340 89
all 3341
imp 3342 89
imp 103 3343
imp 3339 3344
all 3345
spec 120 3215 503
spec 3346 359 3347
spec 3333 360 3348
* 351 154
+ 3350 1
= 3351 3142
imp 3352 89
all 3353
imp 3354 89
= 3194 3350
imp 3356 89
all 3357
imp 3358 89
* 776 214
= 3208 3360
imp 3361 89
all 3362
imp 3363 89
+ 3360 1
= 3365 5
imp 3366 89
all 3367
imp 3368 89
imp 3369 3212
imp 3364 3370
* 348 6
spec 3346 3372 3347
spec 3371 359 3373
= 3215 3372
= 3193 1
imp 3376 3212
spec 105 3215 503
spec 3377 3372 3378
= 1 3350
mulS 348 5
law 3381
refl 3372
law 3383
subst 3380 3372 3215 3382 3384
mp 3375 3379 3385
mp 3359 3374 3386
= 759 351
imp 3388 89
all 3389
imp 3390 89
= 777 776
imp 3392 89
all 3393
imp 3394 89
* 776 5
= 3365 3396
imp 3397 89
all 3398
imp 3399 89
imp 2170 3400
imp 3395 3401
= 2551 2550
imp 3403 89
all 3404
imp 3405 89
* 2550 17
+ 3407 1
* 2550 5
= 3408 3409
imp 3410 89
all 3411
imp 3412 89
imp 103 3413
imp 3406 3414
all 3415
+ 3288 1
= 3417 107
imp 3418 89
all 3419
imp 3420 89
* 3288 17
+ 3422 1
= 3423 143
imp 3424 89
all 3425
imp 3426 89
imp 103 3427
imp 3421 3428
all 3429
all 3430
spec 152 348 503
spec 3431 348 3432
spec 3416 6 3433
spec 3402 1 3434
spec 92 348 503
mp 3391 3435 3436
mp 172 3437 503
mp 3355 3387 3438
mp 3322 3349 3439
= 360 360
spec 3316 17 503
refl 360
law 3443
mp 3441 3442 3444
intro 3445
mp 3318 3440 3446
mp 3198 3313 3447
mp 3152 3192 3448
= 360 357
= 3143 1
imp 3451 3167
spec 105 360 503
spec 3452 357 3453
= 1 3134
refl 357
law 3456
subst 3455 357 350 503 3457
subst 3451 350 357 3458 503
mp 3450 3454 3459
mp 3148 3449 3460
mp 3140 3141 3461
intro 3462
mp 172 3463 2183
intro 3464
dne 3465
intro 3466
intro 3467
intro 3468
gen 3469
gen 3470
gen 3471
gen 3472
gen 3473
gen 3474
mp 370 3132 3475
intro 3476
= 237 122
imp 3478 89
imp 236 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 206 3487
spec 249 5 503
spec 3488 1 3489
spec 612 1 613
spec 97 1 503
mp 97 3491 3492
subst 177 0 1 503 618
mp 177 503 3494
intro 3495
mp 610 3493 3496
mp 206 3490 3497
imp 2582 89
imp 2625 89
all 3500
imp 3501 89
spec 3500 1 503
imp 267 2625
imp 391 2651
all 3505
imp 2092 2666
all 3507
all 3508
spec 312 107 503
spec 3509 17 3510
spec 3506 5 3511
spec 3504 1 3512
mp 241 3513 503
mp 308 3503 3514
intro 3515
mp 3502 503 3516
intro 3517
gen 3518
mp 243 503 3519
intro 3520
dne 3521
mp 3499 503 3522
intro 3523
gen 3524
mp 246 3498 3525
intro 3526
dne 3527
mp 345 503 3528
intro 3529
= 5 5
imp 177 3531
+ 59 17
= 3533 17
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 172 3538
imp 3539 89
imp 206 3540
imp 3541 89
imp 3532 3542
imp 3543 89
spec 343 5 503
refl 5
law 3546
intro 3547
mp 3532 503 3548
imp 206 610
spec 175 0 503
spec 3550 1 3551
mp 206 3552 503
subst 1659 1 0 503 1679
mp 609 3553 3554
intro 3555
dne 3556
intro 3557
mp 3541 3549 3558
intro 3559
mp 3544 3545 3560
intro 3561
mp 345 503 3562
intro 3563
mp 178 3530 3564
intro 3565
dne 3566
gen 3567
gen 3568
mp 347 3477 3569
intro 3570
* 51 51
+ 3572 1
= 3573 69
imp 3574 89
all 3575
imp 3576 89
= 202 3572
imp 3578 89
all 3579
imp 3580 89
= 3573 5
imp 3582 89
all 3583
imp 3584 89
imp 3585 206
imp 3581 3586
spec 2873 3572 2874
spec 3587 59 3588
= 51 3572
= 51 1
imp 3591 206
spec 105 51 503
spec 3592 3572 3593
= 1 3572
spec 56 51 503
refl 3572
law 3597
subst 3595 3572 51 3596 3598
mp 3590 3594 3599
mp 3581 3589 3600
= 3573 143
imp 3602 89
all 3603
imp 3604 89
imp 206 3605
imp 257 3606
* 51 17
+ 3608 1
= 3609 386
imp 3610 89
all 3611
imp 3612 89
imp 103 3613
imp 489 3614
all 3615
= 3609 143
imp 3617 89
all 3618
imp 3619 89
imp 103 3620
imp 257 3621
all 3622
all 3623
spec 152 51 503
spec 3624 5 3625
spec 3616 51 3626
spec 3607 1 3627
mp 284 3628 503
mp 206 3629 503
mp 3577 3601 3630
intro 3631
intro 3632
gen 3633
gen 3634
mp 328 3571 3635
intro 3636
imp 1659 89
spec 196 1 503
spec 195 5 3639
imp 116 89
= 8 107
imp 3642 89
all 3643
imp 3644 89
imp 3641 3645
spec 192 5 503
spec 3646 1 3647
mp 186 3648 503
mp 190 3640 3649
imp 393 116
spec 105 5 503
spec 3651 1 3652
subst 1659 1 5 503 1679
mp 99 3653 3654
mp 103 503 3655
intro 3656
mp 3638 3650 3657
intro 3658
gen 3659
gen 3660
mp 320 3637 3661
intro 3662
spec 3550 17 3551
= 202 154
imp 3665 89
all 3666
imp 3667 89
imp 172 206
imp 3668 3669
spec 2873 179 2874
spec 3670 17 3671
spec 2877 1 2878
mp 97 3673 3492
mp 212 3672 3674
mp 236 3675 2447
mp 257 3664 3676
subst 294 17 0 503 1644
mp 1777 3677 3678
intro 3679
dne 3680
intro 3681
mp 295 503 3682
mp 236 503 2447
spec 299 5 503
mp 238 3685 2439
intro 3686
mp 301 3684 3687
intro 3688
intro 3689
mp 305 3683 3690
intro 3691
intro 3692
gen 3693
gen 3694
gen 3695
gen 3696
mp 313 3663 3697
intro 3698
imp 475 89
all 3700
imp 3701 89
imp 2085 89
all 3703
imp 3704 89
spec 3703 5 503
imp 267 2613
imp 391 2639
all 3708
imp 2092 1035
all 3710
all 3711
spec 278 107 503
spec 3712 17 3713
spec 3709 5 3714
spec 3707 1 3715
mp 241 3716 503
mp 274 3706 3717
intro 3718
mp 3705 503 3719
intro 3720
gen 3721
mp 243 503 3722
intro 3723
dne 3724
mp 3702 503 3725
intro 3726
gen 3727
mp 246 3498 3728
intro 3729
dne 3730
mp 291 503 3731
intro 3732
= 0 0
imp 177 3734
* 5 0
+ 3736 1
= 3737 17
imp 3738 89
imp 317 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 206 3744
imp 3745 89
imp 3735 3746
imp 3747 89
spec 289 0 503
intro 618
mp 3735 503 3750
mp 3745 3751 3558
intro 3752
mp 3748 3749 3753
intro 3754
mp 291 503 3755
intro 3756
mp 178 3733 3757
intro 3758
dne 3759
gen 3760
gen 3761
mp 293 3699 3762
intro 3763
mp 253 503 3682
spec 268 1 503
mp 241 3766 503
intro 3767
intro 3768
mp 271 3765 3769
intro 3770
intro 3771
gen 3772
gen 3773
gen 3774
gen 3775
mp 279 3764 3776
intro 3777
spec 207 1 503
mp 206 3779 503
imp 471 89
all 3781
imp 3782 89
= 237 350
imp 3784 89
imp 236 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
subst 329 5 179 503 3547
= 7 154
imp 3795 89
all 3796
imp 3797 89
+ 2949 5
= 3799 122
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
imp 3806 89
all 3807
spec 231 1 503
spec 230 17 3809
= 7 348
imp 3811 89
all 3812
imp 3813 89
+ 2960 1
= 3815 350
imp 3816 89
imp 3814 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
= 7 351
imp 3826 89
all 3827
imp 3828 89
+ 356 1
= 3830 507
imp 3831 89
imp 3829 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
spec 3838 1 503
= 155 214
imp 3842 89
all 3843
imp 3844 89
imp 3845 3801
imp 3846 89
spec 3820 5 503
mp 3845 503 503
mp 3800 3849 503
intro 3850
mp 3847 3848 3851
intro 3852
mp 3822 3841 3853
intro 3854
mp 3840 503 3855
intro 3856
gen 3857
mp 3802 503 3858
intro 3859
dne 3860
intro 3861
mp 3803 503 503
intro 3863
intro 3864
mp 3805 503 3865
intro 3866
dne 3867
mp 3803 3862 3868
intro 3869
mp 3798 503 503
intro 3871
intro 3872
mp 3805 503 3873
intro 3874
dne 3875
mp 3798 3870 3876
intro 3877
mp 3806 3878 503
mp 3825 503 3879
intro 3880
gen 3881
mp 3808 3810 3882
intro 3883
dne 3884
subst 3793 179 5 3794 3885
mp 3783 503 3886
intro 3887
gen 3888
mp 182 3780 3889
intro 3890
dne 3891
intro 3892
gen 3893
gen 3894
mp 250 3778 3895
intro 3896
= 220 154
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 218 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 230 3907
all 3908
= 3799 0
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3798 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
ind 230
+ 58 0
= 3921 0
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 212 3926
imp 3927 89
spec 3917 0 503
spec 212 1 503
mp 212 503 3930
* 179 0
+ 3932 0
= 3933 0
spec 3923 0 503
* 6 0
+ 3936 0
= 3937 1
mul0 179
law 3939
add0 3932
law 3941
subst 3938 3932 0 3940 3942
mp 3934 3935 3943
intro 3944
mp 3925 3931 3945
intro 3946
mp 3928 3929 3947
intro 3948
mp 3919 3920 3949
+ 359 5
= 3951 214
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3814 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
mp 224 503 503
intro 3962
intro 3963
mp 226 503 3964
intro 3965
dne 3966
* 351 1
+ 3968 5
= 3969 348
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3829 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
= 6 214
imp 3980 89
s 154
+ 3982 1
= 3983 348
imp 3984 89
all 3985
imp 3986 89
+ 359 154
= 3988 214
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
spec 3977 6 503
= 155 348
imp 3997 89
all 3998
imp 3999 89
imp 2398 89
s 214
+ 4002 1
= 4003 5
imp 4004 89
all 4005
imp 4006 89
imp 4001 4007
imp 2170 4008
spec 196 6 503
spec 4009 214 4010
mp 4000 4011 503
mp 3981 4012 503
mp 3987 503 4013
+ 219 6
= 4015 154
spec 3990 1 503
+ 356 154
= 4018 1
s 220
+ 356 17
s 4021
= 4022 179
refl 4020
law 4024
subst 4023 220 17 503 4025
addS 219 5
law 4027
subst 4019 4020 154 4026 4028
mp 4016 4017 4029
intro 4030
mp 3992 4014 4031
intro 4032
mp 3995 3996 4033
intro 4034
mp 3979 503 4035
intro 4036
+ 359 0
= 4038 214
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 2864 4043
imp 4044 89
spec 3977 0 503
spec 212 107 503
mp 2864 503 4047
* 214 179
+ 4049 0
= 4050 154
spec 4040 179 503
+ 3372 0
= 4053 1
+ 219 214
= 3215 1
+ 64 1
+ 64 154
= 4057 4058
= 1 348
= 1 154
refl 6
law 4062
subst 4061 6 214 503 4063
subst 4060 214 6 4064 2274
+ 58 6
refl 4066
law 4067
subst 4059 6 214 4065 4068
subst 4056 4015 154 4029 4069
mulS 214 1
law 4071
add0 4049
law 4073
subst 4054 4049 4055 4072 4074
subst 4054 4055 154 4070 4075
mp 4051 4052 4076
intro 4077
mp 4042 4048 4078
intro 4079
mp 4045 4046 4080
intro 4081
mp 3979 503 4082
intro 4083
mp 3981 4037 4084
intro 4085
dne 4086
mp 3979 503 4087
intro 4088
gen 4089
mp 223 3967 4090
intro 4091
dne 4092
intro 4093
mp 218 503 503
intro 4095
intro 4096
mp 226 503 4097
intro 4098
dne 4099
mp 218 4094 4100
mp 3961 503 4101
intro 4102
gen 4103
mp 229 503 4104
intro 4105
dne 4106
intro 4107
gen 4108
mp 3909 3950 4109
gen 4110
mp 232 3897 4111
intro 4112
gen 3674
mp 213 4113 4114
intro 4115
spec 184 1 503
mp 178 4117 3556
intro 4118
gen 4119
mp 208 4116 4120
intro 4121
= 155 17
imp 4123 89
all 4124
imp 4125 89
spec 167 5 503
= 371 17
imp 4128 89
all 4129
imp 4130 89
imp 103 2170
imp 4131 4132
= 349 17
imp 4134 89
all 4135
imp 4136 89
imp 103 2868
imp 4137 4138
all 4139
spec 120 6 503
spec 4140 1 4141
spec 4133 5 4142
imp 394 2170
imp 116 4144
spec 196 5 503
spec 4145 1 4146
mp 103 4147 503
mp 173 4148 503
mp 172 4143 4149
mp 190 4150 503
mp 4126 4127 4151
intro 4152
dne 4153
intro 4154
intro 4155
gen 4156
gen 4157
mp 201 4122 4158
intro 4159
mp 178 4117 503
spec 425 1 503
+ 348 5
= 4163 1
= 1 128
refl 130
law 4166
subst 4165 130 17 503 4167
subst 294 17 130 4168 1644
= 4163 123
+ 51 1553
+ 107 179
+ 122 6
= 1 4173
= 4173 1
+ 107 202
+ 122 2360
= 4177 1
+ 51 108
+ 51 2326
= 4180 202
= 123 3042
spec 15 107 503
spec 4182 1 4183
refl 4179
law 4185
subst 4181 108 1553 4184 4186
+ 122 202
+ 51 123
= 4188 4189
+ 350 8
+ 5 911
= 4191 4192
all 4193
spec 34 107 503
spec 4194 51 4195
spec 4190 1 4196
subst 4178 4179 4171 4187 4197
= 4173 123
= 6 1
+ 1 51
spec 15 1 503
spec 14 51 4202
= 1 2399
= 2399 1
s 1741
= 2407 179
add0 1
law 4208
refl 4206
law 4210
subst 4207 1741 1 4209 4211
addS 1 0
law 4213
subst 4205 4206 179 4212 4214
refl 4201
law 4216
subst 4204 4201 179 4215 4217
subst 4200 4201 202 4203 4218
refl 4172
law 4220
subst 4199 179 202 4219 4221
subst 4175 4176 4171 4198 4222
subst 4174 4172 4171 4223 4221
+ 51 107
+ 4225 1
+ 51 122
+ 4227 5
= 4228 1
+ 4227 1
= 4230 4189
+ 2360 1
+ 51 8
= 4232 4233
all 4234
spec 23 51 503
spec 4235 107 4236
spec 4231 1 4237
subst 4229 4179 4171 4187 4238
= 4163 13
+ 107 51
spec 4182 51 4183
+ 122 51
= 1 4243
= 4243 1
+ 107 0
s 4246
+ 122 0
s 4248
= 4249 179
add0 107
law 4251
refl 4247
law 4253
subst 4250 4246 107 4252 4254
addS 107 0
law 4256
subst 4245 4247 214 4255 4257
refl 4241
law 4259
subst 4244 4241 214 4258 4260
subst 2238 4241 4225 4242 4261
refl 371
law 4263
subst 4240 214 4225 4262 4264
subst 4164 4226 4171 4239 4265
subst 4164 4171 4172 4224 4266
subst 4170 179 5 3794 4267
subst 4164 130 17 4169 4268
mp 4128 4162 4269
intro 4270
mp 427 503 4271
intro 4272
gen 4273
mp 182 4161 4274
intro 4275
dne 4276
mp 4131 503 4277
intro 4278
= 107 108
= 1 4246
add0 17
law 4282
refl 2408
law 4284
subst 4281 2408 17 4283 4285
subst 4280 0 1 3554 4286
subst 1855 25 5 503 4287
mp 37 503 4288
intro 4289
dne 4290
mp 4131 503 4291
intro 4292
mp 178 4279 4293
intro 4294
dne 4295
mp 4131 503 4296
intro 4297
gen 4298
mp 102 503 4299
intro 4300
dne 4301
intro 4302
intro 4303
gen 4304
gen 4305
mp 197 4160 4306
intro 4307
imp 172 89
= 8 154
imp 4310 89
all 4311
imp 4312 89
imp 4309 4313
all 4314
imp 192 4315
all 4316
imp 97 89
= 8 0
imp 4319 89
all 4320
imp 4321 89
imp 4318 4322
all 4323
ind 192
mp 97 503 3492
intro 4326
dne 4327
intro 4328
gen 4329
mp 4324 4325 4330
= 25 214
imp 4332 89
all 4333
imp 4334 89
= 8 348
imp 4336 89
all 4337
imp 4338 89
spec 161 1 503
spec 160 17 4340
= 123 5
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4346 973
spec 4347 1 503
imp 4345 2896
spec 161 17 503
spec 4349 1 4350
mp 116 4351 503
subst 2868 179 5 3794 4352
mp 4131 503 4353
intro 4354
mp 3641 4348 4355
mp 3645 4341 4356
subst 4339 179 5 3794 4357
mp 4335 503 4358
intro 4359
gen 4360
mp 182 4161 4361
intro 4362
dne 4363
mp 4313 503 4364
intro 4365
= 8 214
imp 4367 89
all 4368
imp 4369 89
spec 97 6 503
subst 4370 0 1 3554 4371
mp 4313 503 4372
intro 4373
mp 178 4366 4374
intro 4375
dne 4376
intro 4377
gen 4378
intro 4379
gen 4380
mp 4317 4331 4381
mp 193 4308 4382
intro 4383
= 179 0
imp 4385 89
= 6 179
imp 4387 89
all 4388
imp 4389 89
imp 4386 4390
imp 184 4391
all 4392
imp 3734 89
= 0 179
imp 4395 89
all 4396
imp 4397 89
imp 4394 4398
ind 184
mp 3734 503 618
intro 4401
dne 4402
intro 4403
mp 4399 4400 4404
= 179 179
spec 4388 1 503
refl 179
law 4408
mp 4406 4407 4409
intro 4410
intro 4411
intro 4412
gen 4413
mp 4393 4405 4414
mp 185 4384 4415
intro 4416
mp 172 4143 503
spec 105 1 503
spec 104 5 4419
subst 329 5 1 503 3547
mp 1659 4420 4421
mp 190 4418 4422
mp 4126 4127 4423
intro 4424
intro 4425
gen 4426
gen 4427
mp 176 4417 4428
intro 4429
nz 1
law 4431
+ 5 179
= 4433 2406
+ 1 6
= 4435 1741
= 6 0
imp 4436 4437
+ 1 154
= 4439 13
= 154 5
imp 4440 4441
all 4442
spec 46 179 503
spec 4443 0 4444
spec 4438 5 4445
+ 17 6
= 4447 1
+ 154 5
= 4449 1
= 1 2408
refl 2406
law 4452
subst 4451 2406 5 2412 4453
subst 4450 5 2406 4454 503
+ 51 13
= 1 4449
+ 2362 5
= 4458 1
+ 51 18
= 4460 202
spec 2400 1 2401
refl 4233
law 4463
subst 4461 8 13 4462 4464
+ 2362 1
+ 51 25
= 4466 4467
spec 4235 5 4236
spec 4468 1 4469
subst 4459 4233 4456 4465 4470
= 4449 13
refl 7
law 4473
subst 4472 6 2360 2422 4474
subst 4450 4232 4456 4471 4475
subst 4457 7 4456 4476 4474
+ 5 202
+ 17 2360
= 4479 1
+ 17 202
= 4481 4467
+ 107 8
+ 5 108
= 4483 4484
all 4485
spec 34 5 503
spec 4486 51 4487
spec 4482 1 4488
subst 4480 4233 4456 4465 4489
= 4447 25
refl 4433
law 4492
subst 4491 179 202 4219 4493
subst 4448 4478 4456 4490 4494
subst 4448 4456 7 4477 4495
subst 4448 7 2406 4455 4496
mp 4434 4446 4497
mp 4385 4432 4498
mp 89 503 4499
intro 4500
gen 4501
mp 165 503 4502
intro 4503
dne 4504
intro 4505
gen 4506
mp 168 4430 4507
intro 4508
spec 2931 1 503
= 2507 179
= 1 130
refl 25
law 4513
subst 4512 25 5 503 4514
subst 329 5 25 4515 3547
= 2507 1
+ 51 42
s 25
= 1 2508
= 2508 1
+ 42 51
+ 5 107
+ 4523 51
= 4524 1
+ 1 2362
= 4478 4233
spec 34 1 503
spec 33 51 4528
spec 4527 17 4529
+ 1 2403
+ 5 4241
= 4532 8
spec 2366 51 2367
refl 4531
law 4535
subst 4533 2403 2362 4534 4536
+ 4523 1
= 4538 4484
spec 23 1 503
spec 22 17 4540
spec 4539 51 4541
subst 4525 4531 4526 4537 4542
subst 4525 4526 4518 4530 4543
s 42
= 1 4524
+ 42 0
s 4547
+ 4523 0
s 4549
= 4550 179
add0 42
law 4552
refl 4548
law 4554
subst 4551 4547 42 4553 4555
addS 42 0
law 4557
subst 4525 4548 4545 4556 4558
refl 4522
law 4560
subst 4546 4522 4545 4559 4561
= 2508 179
spec 2366 1 2367
refl 4519
law 4565
subst 4563 25 42 4564 4566
subst 4521 4545 4522 4562 4567
subst 4521 4522 4518 4544 4568
subst 4520 4519 4518 4569 4566
+ 4225 5
= 4571 1
+ 51 130
= 4573 202
refl 4467
law 4575
subst 4574 25 42 4564 4576
= 4226 4179
spec 4235 17 4236
spec 4578 1 4579
subst 4572 4467 4518 4577 4580
= 2507 13
= 214 1
= 1 4241
= 4241 1
= 4247 179
refl 2409
law 4587
subst 4586 2408 17 4283 4588
addS 17 0
law 4590
subst 4585 2409 154 4589 4591
refl 2403
law 4593
subst 4584 2403 154 4592 4594
subst 4583 2403 2362 4534 4595
refl 155
law 4597
subst 4582 154 2362 4596 4598
subst 4517 4466 4518 4581 4599
subst 4517 4518 4519 4570 4600
subst 4511 25 5 4516 4601
mp 156 4510 4602
intro 4603
mp 2933 503 4604
intro 4605
gen 4606
mp 102 503 4607
intro 4608
dne 4609
intro 4610
gen 4611
gen 4612
mp 162 4509 4613
intro 4614
= 1625 141
imp 4616 89
all 4617
imp 4618 89
* 507 122
+ 4620 1
= 4621 1624
imp 4622 89
all 4623
imp 4624 89
* 5 107
+ 4626 490
+ 1624 4627
= 4628 141
spec 4623 4627 503
* 17 122
+ 4631 64
+ 4620 4632
= 4633 2249
+ 507 17
= 1 4635
refl 2336
law 4637
subst 4636 2336 122 503 4638
subst 654 122 2336 4639 3056
* 4635 5
+ 4631 4641
+ 4620 4642
* 4635 1
= 4643 4644
= 1 2326
refl 108
law 4647
subst 4646 108 17 503 4648
subst 294 17 108 4649 1644
= 4643 1
* 107 350
+ 4626 4652
+ 3109 4653
+ 64 4654
* 2336 108
* 4635 2326
= 1 4657
= 4657 1
+ 5 350
* 4660 1553
+ 17 507
+ 5 122
* 4662 4663
= 4664 1
+ 64 4626
+ 3109 4652
+ 4666 4667
+ 2245 4631
* 122 507
+ 1400 4670
+ 4669 4671
= 4672 1
+ 4626 4667
+ 64 4674
+ 4631 4671
+ 2245 4676
= 4677 2257
+ 1400 1
+ 4631 4679
+ 4631 1
+ 1400 4681
= 4680 4682
+ 4652 8
+ 4652 1
+ 5 4685
= 4684 4686
all 4687
spec 34 4626 503
spec 4688 3109 4689
spec 4683 4652 4690
refl 4675
law 4692
subst 4678 4674 4654 4691 4693
+ 4669 1
+ 2245 4681
= 4695 4696
+ 2258 5
+ 4698 1
+ 2258 8
= 4699 4700
all 4701
spec 23 64 503
spec 4702 4626 4703
spec 4697 4667 4704
subst 4673 4675 4655 4694 4705
* 5 1553
* 350 1553
+ 4707 4708
* 17 4663
* 507 4663
+ 4710 4711
= 4712 1
+ 4666 4708
+ 4669 4711
= 4715 4695
= 4711 1
+ 562 1624
+ 1441 4620
= 4719 1
+ 3109 1624
+ 1400 4620
= 4722 4679
spec 1421 107 1422
refl 4721
law 4725
subst 4723 1624 4652 4724 4726
+ 1 4620
= 4719 4728
spec 1421 1 1422
refl 4718
law 4731
subst 4729 562 3109 4730 4732
subst 4720 4721 4667 4727 4733
* 507 8
+ 1441 630
= 4735 4736
* 513 8
+ 678 660
= 4738 4739
all 4740
spec 74 350 503
spec 4741 1 4742
spec 4737 107 4743
subst 4717 4718 4667 4734 4744
refl 4714
law 4746
subst 4716 4708 4667 4745 4747
+ 1 4711
= 4712 4749
= 4710 1
+ 59 4626
+ 69 4631
+ 1 4631
= 4753 4754
= 70 2726
spec 66 5 503
spec 4756 1 4757
refl 4752
law 4759
subst 4755 59 64 4758 4760
* 107 8
+ 143 296
= 4762 4763
all 4764
spec 74 5 503
spec 4765 1 4766
spec 72 107 4767
subst 4751 4752 4666 4761 4768
refl 4709
law 4770
subst 4750 4707 4666 4769 4771
subst 4713 4714 4668 4748 4772
* 4662 1
+ 70 630
= 4774 4775
* 130 1
+ 296 59
= 4777 4778
all 4779
spec 80 5 503
spec 4780 350 4781
spec 4776 1553 4782
subst 4665 4709 4668 4773 4783
subst 4665 4668 4655 4706 4784
* 4660 108
* 4662 2326
= 4787 4774
refl 4786
law 4789
subst 4788 108 1553 4184 4790
* 1 2326
= 4657 4792
+ 1 507
= 730 4794
spec 15 350 503
spec 4795 5 4796
refl 4656
law 4798
subst 4793 2336 4660 4797 4799
subst 4659 4786 4661 4791 4800
subst 4659 4661 4655 4785 4801
subst 4658 4656 4655 4802 4799
+ 3109 4626
+ 64 4804
+ 4652 4805
+ 1400 4631
+ 2245 4807
+ 4670 4808
= 4809 1
+ 4652 4804
+ 64 4811
+ 4670 4807
+ 2245 4813
= 4814 2257
= 4813 1
+ 4652 4626
+ 3109 4817
+ 4670 4631
+ 1400 4819
= 4820 4679
+ 4670 1
+ 1 4670
= 4822 4823
spec 15 4652 503
spec 4824 4626 4825
refl 4818
law 4827
subst 4821 4817 4653 4826 4828
+ 4670 4679
+ 1400 4822
= 4830 4831
* 350 513
+ 4833 8
+ 4833 1
+ 5 4835
= 4834 4836
all 4837
spec 34 4652 503
spec 4838 3109 4839
spec 4832 4626 4840
subst 4816 4818 4654 4829 4841
refl 4812
law 4843
subst 4815 4811 4654 4842 4844
+ 4670 2257
+ 2245 4822
= 4846 4847
spec 4838 64 4839
spec 4848 4804 4849
subst 4810 4812 4655 4845 4850
* 2336 1
+ 4626 4852
+ 4652 4853
+ 4670 4642
= 4855 4822
= 4642 1
+ 64 3109
+ 4626 4858
+ 2245 1400
+ 4631 4860
= 4861 1
+ 4626 3109
+ 64 4863
+ 4631 1400
+ 2245 4865
= 4866 2257
= 4681 4754
spec 15 4626 503
spec 4868 3109 4869
refl 4864
law 4871
subst 4867 4863 4804 4870 4872
+ 4631 2257
= 4874 4696
spec 4688 64 4689
spec 4875 3109 4876
subst 4862 4864 4805 4873 4877
= 4642 4681
= 4641 1
* 4660 1
* 4662 5
= 4882 1
+ 59 562
+ 69 1441
= 4885 1
+ 64 562
+ 2245 1441
= 4888 2257
refl 4887
law 4890
subst 4889 562 3109 4730 4891
+ 1 1441
= 4885 4893
refl 4884
law 4895
subst 4894 59 64 4758 4896
subst 4886 4887 4858 4892 4897
spec 4776 1 4782
subst 4883 4884 4858 4898 4899
= 4641 64
refl 4852
law 4902
subst 4901 2336 4660 4797 4903
subst 4880 4881 4858 4900 4904
refl 4853
law 4906
subst 4879 4852 4858 4905 4907
subst 4857 4859 4805 4878 4908
refl 4854
law 4910
subst 4856 4853 4805 4909 4911
+ 1 4642
= 4643 4913
+ 1624 4853
refl 4915
law 4916
subst 4914 1624 4652 4724 4917
subst 4651 4854 4806 4912 4918
subst 4651 4806 4655 4851 4919
subst 4651 4655 4656 4803 4920
subst 4645 108 17 4650 4921
subst 4634 2336 122 4640 4922
mp 4629 4630 4923
intro 4924
mp 4625 503 4925
intro 4926
gen 4927
mp 111 503 4928
intro 4929
dne 4930
mp 4619 503 4931
intro 4932
gen 4933
mp 126 503 4934
intro 4935
dne 4936
intro 4937
intro 4938
gen 4939
gen 4940
gen 4941
gen 4942
mp 153 4615 4943
intro 4944
+ 2474 1
= 4946 128
imp 4947 89
all 4948
imp 4949 89
+ 2493 1
= 4951 2474
imp 4952 89
all 4953
imp 4954 89
+ 2474 8
= 4956 128
spec 4953 8 503
+ 2493 18
= 4959 1553
+ 4635 1
= 4959 4961
= 4959 1
+ 107 350
+ 5 4964
+ 1 4965
+ 2336 108
+ 4635 2326
= 1 4968
= 4968 1
+ 4660 1553
+ 4662 4663
= 4972 1
+ 1 4964
+ 5 4974
spec 4486 1 4487
spec 32 4964 4976
+ 350 1553
+ 5 4978
+ 507 4663
+ 17 4980
= 4981 25
= 4980 1
+ 1 2474
+ 5 2493
= 4985 8
spec 4795 107 4796
refl 4984
law 4988
subst 4986 2474 4964 4987 4989
+ 507 8
+ 5 730
= 4991 4992
+ 513 8
+ 5 736
= 4994 4995
all 4996
spec 34 350 503
spec 4997 1 4998
spec 4993 107 4999
subst 4983 4984 4974 4990 5000
refl 4979
law 5002
subst 4982 4978 4974 5001 5003
+ 4662 1
+ 17 730
= 5005 5006
+ 130 1
= 5008 4483
all 5009
spec 23 5 503
spec 5010 350 5011
spec 5007 1553 5012
subst 4973 4979 4975 5004 5013
subst 4973 4975 4966 4977 5014
+ 4660 108
+ 4662 2326
= 5017 5005
refl 5016
law 5019
subst 5018 108 1553 4184 5020
+ 1 2326
= 4968 5022
refl 4967
law 5024
subst 5023 2336 4660 4797 5025
subst 4970 5016 4971 5021 5026
subst 4970 4971 4966 5015 5027
subst 4969 4967 4966 5028 5025
+ 4964 13
+ 122 507
+ 5 17
+ 5031 5032
= 5033 1
+ 1 4660
+ 107 5035
+ 5 4662
+ 122 5037
= 5038 1
+ 107 4660
+ 1 5040
+ 122 4662
+ 5 5042
= 5043 8
+ 122 25
+ 17 123
= 5045 5046
spec 4194 5 4195
spec 5047 350 5048
refl 5041
law 5050
subst 5044 5040 4965 5049 5051
+ 122 8
+ 5 123
= 5053 5054
spec 4194 1 4195
spec 5055 4660 5056
subst 5039 5041 4966 5052 5057
+ 350 13
+ 107 5059
+ 507 5032
+ 122 5061
= 5062 123
= 5061 1
+ 1 2336
+ 5 4635
= 5066 8
refl 5065
law 5068
subst 5067 2336 4660 4797 5069
spec 4993 5 4999
subst 5064 5065 5035 5070 5071
refl 5060
law 5073
subst 5063 5059 5035 5072 5074
+ 5031 1
+ 122 730
= 5076 5077
+ 2336 1
= 5079 4191
all 5080
spec 23 107 503
spec 5081 350 5082
spec 5078 13 5083
subst 5034 5060 5036 5075 5084
subst 5034 5036 4966 5058 5085
+ 4964 8
+ 5031 18
= 5088 5076
refl 5087
law 5090
subst 5089 8 13 4462 5091
+ 1 18
= 4959 5093
refl 4956
law 5095
subst 5094 2474 4964 4987 5096
subst 4963 5087 5030 5092 5097
subst 4963 5030 4966 5086 5098
subst 4963 4966 4967 5029 5099
subst 4962 108 17 4650 5100
subst 4960 2336 122 4640 5101
mp 4957 4958 5102
intro 5103
mp 4955 503 5104
intro 5105
gen 5106
mp 111 503 5107
intro 5108
dne 5109
mp 4950 503 5110
intro 5111
gen 5112
mp 126 503 5113
intro 5114
dne 5115
intro 5116
intro 5117
gen 5118
gen 5119
gen 5120
gen 5121
mp 140 4945 5122
intro 5123
= 123 17
imp 5125 89
all 5126
imp 5127 89
= 5053 17
spec 2914 8 503
+ 350 18
= 5131 1
= 5131 13
+ 350 17
= 1 5134
refl 2326
law 5136
subst 5135 2326 107 503 5137
subst 2583 107 2326 5138 1069
+ 1 4663
+ 2326 1
+ 5134 5
= 1 5142
= 5142 1
+ 4663 1
+ 17 350
+ 5146 5
= 5147 1
+ 5 3042
spec 32 122 4976
+ 17 2336
= 5151 25
= 911 3045
spec 15 122 503
spec 5153 1 5154
refl 5054
law 5156
subst 5152 123 3042 5155 5157
+ 5146 1
+ 17 911
= 5159 5160
spec 5010 122 5011
spec 5161 1 5162
subst 5148 5054 5149 5158 5163
subst 5148 5149 5140 5150 5164
= 5142 13
spec 5153 5 5154
refl 5141
law 5168
subst 5166 2326 4663 5167 5169
subst 5144 5145 5140 5165 5170
subst 5143 5141 5140 5171 5169
+ 122 13
+ 350 5032
= 5174 1
+ 5 5134
= 5176 8
refl 5022
law 5178
subst 5177 2326 4663 5167 5179
all 4993
spec 34 122 503
spec 5181 1 5182
spec 4193 5 5183
subst 5175 5022 5140 5180 5184
= 5131 911
refl 5053
law 5187
subst 5186 8 13 4462 5188
subst 5132 5173 5140 5185 5189
subst 5132 5140 5141 5172 5190
subst 5133 2326 107 5139 5191
subst 5132 108 17 4650 5192
mp 5129 5130 5193
intro 5194
mp 2916 503 5195
intro 5196
gen 5197
mp 111 503 5198
intro 5199
dne 5200
mp 5128 503 5201
intro 5202
gen 5203
mp 111 503 5204
intro 5205
dne 5206
intro 5207
intro 5208
gen 5209
gen 5210
gen 5211
mp 121 5124 5212
intro 5213
= 2406 1
spec 101 0 503
= 2408 1
subst 5217 5 1 503 2412
mp 5215 5216 5218
intro 5219
intro 5220
gen 5221
gen 5222
mp 106 5214 5223
intro 5224
spec 95 1 503
mp 3 5226 2722
intro 5227
gen 5228
mp 98 5225 5229
intro 5230
= 1741 1
spec 90 0 503
mp 5232 5233 4209
intro 5234
gen 5235
mp 93 5231 5236
intro 5237
* 69 179
* 5 179
* 17 5240
= 5239 5241
imp 84 5242
all 5243
* 59 0
* 1 0
* 5 5246
= 5245 5247
ind 84
* 69 0
= 5250 1
* 17 0
= 5252 70
= 1 3736
mul0 1
law 5255
refl 5246
law 5257
subst 5254 5246 0 5256 5258
refl 3736
law 5260
subst 5253 0 5246 5259 5261
= 1 5252
mul0 5
law 5264
subst 5263 3736 0 5265 5261
subst 609 3736 5247 5262 5266
mul0 59
law 5268
subst 5251 0 5247 5267 5269
mp 5248 5249 5270
* 262 6
= 5272 1
+ 82 69
* 262 5
+ 5275 262
= 5276 1
+ 83 69
* 107 69
+ 5279 262
= 5280 1
+ 59 5
* 17 5282
+ 69 17
* 107 5284
= 5285 296
= 1 440
mulS 5 1
law 5288
refl 5240
law 5290
subst 5287 5240 5282 5289 5291
refl 5283
law 5293
subst 5286 5282 5240 5292 5294
= 1 5285
* 107 237
+ 5279 296
= 5297 5298
spec 2391 59 2392
spec 5299 5 5300
subst 5296 5283 5278 5301 5294
subst 5281 5283 5241 5295 5302
= 5276 2378
refl 5274
law 5305
subst 5304 82 83 503 5306
subst 5277 5278 5241 5303 5307
mulS 69 1
law 5309
subst 5273 5274 5241 5308 5310
intro 5311
gen 5312
mp 5244 5271 5313
gen 5314
gen 5315
mp 87 5238 5316
intro 5317
* 2333 5
= 5319 1
* 1 18
* 5 2333
= 5322 1
+ 2726 64
+ 4626 2245
= 5325 1
+ 70 64
+ 143 2245
= 5328 450
spec 66 1 503
spec 65 5 5330
refl 5327
law 5332
subst 5329 64 59 5331 5333
= 5325 2246
spec 65 17 5330
refl 5324
law 5337
subst 5335 2726 70 5336 5338
subst 5326 5327 77 5334 5339
* 5 108
+ 4626 59
= 5341 5342
spec 74 1 503
spec 73 17 5344
spec 5343 5 5345
subst 5323 5324 77 5340 5346
* 2333 1
* 1 2333
= 5348 5349
spec 66 18 503
spec 5350 1 5351
subst 5320 5321 77 5347 5352
gen 5353
gen 5354
gen 5355
mp 81 5318 5356
intro 5357
* 17 4433
* 17 179
+ 69 5360
= 5359 5361
imp 72 5362
all 5363
* 5 1741
+ 59 3736
= 5365 5366
ind 72
* 17 2406
= 5369 1
= 69 1
+ 59 0
+ 69 0
= 5373 237
refl 5372
law 5375
subst 5374 0 3736 5266 5376
= 1 5373
add0 59
law 5379
subst 5378 5372 59 5380 5376
subst 5371 5372 5366 5377 5381
= 5369 70
refl 5365
law 5384
subst 5383 1741 1 4209 5385
subst 5370 59 5366 5382 5386
mp 5367 5368 5387
* 107 4447
= 5389 1
* 17 9
s 18
* 107 5392
= 5393 1
+ 68 17
* 107 18
+ 5396 107
= 5397 1
+ 71 17
+ 262 143
+ 5400 107
= 5401 1
+ 70 17
+ 69 5403
+ 143 107
+ 262 5405
= 5406 263
* 107 6
= 1 5408
mulS 17 1
law 5410
refl 5360
law 5412
subst 5409 5360 5403 5411 5413
refl 5404
law 5415
subst 5407 5403 5360 5414 5416
+ 5400 1
+ 262 450
= 5418 5419
+ 1824 1
+ 376 8
= 5421 5422
all 5423
spec 23 69 503
spec 5424 70 5425
spec 5420 17 5426
subst 5402 5404 5361 5417 5427
= 5397 1553
refl 5395
law 5430
subst 5429 68 71 503 5431
subst 5398 5399 5361 5428 5432
mulS 17 8
law 5434
subst 5394 5395 5361 5433 5435
= 5389 296
addS 5 1
law 5438
refl 5359
law 5440
subst 5437 4433 9 5439 5441
subst 5390 5391 5361 5436 5442
intro 5443
gen 5444
mp 5364 5388 5445
gen 5446
gen 5447
mp 75 5358 5448
intro 5449
* 179 5
= 5240 5451
imp 65 5452
all 5453
= 5246 48
ind 65
= 3736 1
= 1 2724
spec 49 1 503
refl 48
law 5460
subst 5458 48 0 5459 5461
subst 5457 0 48 5462 5256
mp 5455 5456 5463
= 440 1
= 5284 1
+ 64 5
* 6 17
= 1 5468
spec 62 1 503
spec 61 5 5470
refl 5451
law 5472
subst 5469 5451 5467 5471 5473
= 5284 42
refl 5282
law 5476
subst 5475 59 64 503 5477
subst 5466 5467 5451 5474 5478
subst 5465 5282 5451 5479 5289
intro 5480
gen 5481
mp 5454 5464 5482
gen 5483
mp 67 5450 5484
intro 5485
* 6 179
+ 5240 179
= 5487 5488
imp 61 5489
all 5490
+ 5246 0
= 3932 5492
ind 61
= 3936 1
+ 3736 0
= 1 5496
add0 5246
law 5498
refl 5492
law 5500
subst 5497 5492 5246 5499 5501
subst 609 5246 5492 5502 5259
subst 5495 0 5492 5503 3940
mp 5493 5494 5504
* 154 6
= 5506 1
+ 2946 154
= 5508 1
+ 60 6
+ 69 5
+ 5511 154
= 5512 1
+ 60 5
s 5514
+ 5511 17
s 5516
= 5517 1
+ 5282 1
s 5519
+ 5284 5
s 5521
= 5522 1
+ 5282 179
+ 5284 6
= 5525 4435
refl 5524
law 5527
subst 5526 5282 5240 5292 5528
= 1 5525
addS 5282 1
law 5531
subst 5530 5524 5520 5532 5528
subst 5523 5524 5488 5529 5533
= 5517 179
+ 5511 1
+ 237 5
= 5536 5537
+ 2243 1
+ 263 5
= 5539 5540
all 5541
spec 29 59 503
spec 5542 1 5543
spec 5538 5 5544
refl 5515
law 5546
subst 5535 5514 5519 5545 5547
subst 5518 5520 5488 5534 5548
addS 60 5
law 5550
subst 5513 5515 5488 5549 5551
= 5508 4439
subst 5553 58 60 503 4068
subst 5509 5510 5488 5552 5554
mulS 6 1
law 5556
subst 5507 4066 5488 5555 5557
intro 5558
gen 5559
mp 5491 5505 5560
gen 5561
mp 63 5486 5562
intro 5563
* 51 179
= 5565 179
imp 56 5566
all 5567
* 51 0
= 5569 0
ind 56
mul0 51
law 5572
mp 5570 5571 5573
* 51 6
= 5575 1
+ 55 51
* 51 5
+ 5578 51
= 5579 1
+ 55 0
s 5581
+ 5578 0
s 5583
= 5584 1
s 55
s 5578
= 5587 179
refl 5586
law 5589
subst 5588 55 1 503 5590
= 5584 179
add0 55
law 5593
refl 5582
law 5595
subst 5592 5581 55 5594 5596
subst 5585 5586 179 5591 5597
addS 55 0
law 5599
subst 5580 5582 179 5598 5600
mulS 51 1
law 5602
subst 5576 5577 179 5601 5603
intro 5604
gen 5605
mp 5568 5574 5606
mp 57 5564 5607
intro 5608
* 5 51
= 5610 1
+ 5246 1
+ 3736 5
= 5613 1
= 5613 13
refl 5612
law 5616
subst 5615 5246 0 5256 5617
subst 5614 2 1 2722 5618
mulS 1 0
law 5620
subst 5611 5612 1 5619 5621
gen 5622
mp 54 5609 5623
intro 5624
* 0 179
= 5626 0
imp 49 5627
all 5628
* 0 0
= 5630 0
ind 49
mul0 0
law 5633
mp 5631 5632 5634
* 0 6
= 5636 1
+ 48 0
+ 2724 0
= 5639 1
add0 48
law 5641
subst 5640 48 0 503 5642
mulS 0 1
law 5644
subst 5637 5638 0 5643 5645
intro 5646
gen 5647
mp 5629 5635 5648
mp 50 5625 5649
intro 5650
= 108 25
imp 5652 1822
= 123 8
imp 5654 2775
all 5655
spec 40 17 503
spec 5656 5 5657
spec 5653 1 5658
= 130 1
= 4523 1
spec 14 5 4202
subst 5661 13 8 5662 503
subst 5660 42 8 5663 4564
mp 36 5659 5664
intro 5665
gen 5666
gen 5667
gen 5668
mp 47 5651 5669
intro 5670
+ 17 179
= 5672 4433
imp 5673 37
imp 38 5674
all 5675
= 2406 1741
imp 5677 99
ind 38
subst 5217 1741 1 4209 503
subst 393 2406 1 5680 4454
intro 5681
mp 5678 5679 5682
= 4519 9
inj 25 8
law 5685
+ 107 6
= 5687 1
subst 5688 4433 9 5439 503
= 1 5687
addS 17 1
law 5691
refl 5672
law 5693
subst 5690 5672 4519 5692 5694
subst 4521 5672 9 5689 5695
mp 5684 5686 5696
mp 36 503 5697
intro 5698
intro 5699
gen 5700
mp 5676 5683 5701
gen 5702
gen 5703
mp 41 5671 5704
intro 5705
+ 107 18
= 5707 1
+ 2333 5
= 5709 1
+ 5032 1
+ 17 107
+ 5712 1
+ 17 108
= 5713 5714
spec 5010 17 5011
spec 5715 1 5716
= 5709 13
spec 2366 5 2367
refl 19
law 5720
subst 5718 18 5032 5719 5721
subst 5710 5711 31 5717 5722
= 1 5709
+ 2333 1
+ 107 25
= 5725 5726
= 5141 5053
all 5728
spec 23 17 503
spec 5729 5 5730
spec 5727 1 5731
subst 5724 19 20 5732 5721
subst 5708 19 31 5723 5733
gen 5734
gen 5735
gen 5736
mp 35 5706 5737
intro 5738
+ 17 13
+ 130 17
= 1 5741
spec 5729 1 5730
spec 5009 5 5743
refl 26
law 5745
subst 5742 26 5740 5744 5746
= 5707 108
refl 20
law 5749
subst 5748 8 13 4462 5750
subst 5708 5740 26 5747 5751
subst 5710 20 26 5752 5732
gen 5753
gen 5754
gen 5755
mp 30 5739 5756
intro 5757
+ 18 179
+ 17 4433
= 5759 5760
imp 21 5761
all 5762
+ 8 0
+ 5 1741
= 5764 5765
ind 21
+ 18 0
= 5768 1
= 18 25
= 1 2406
refl 1741
law 5772
subst 5771 1741 1 4209 5773
refl 8
law 5775
subst 5770 1 1741 5774 5776
add0 8
law 5778
subst 5769 8 5765 5777 5779
mp 5766 5767 5780
+ 2333 6
= 5782 1
s 19
s 5709
= 5785 1
s 20
s 5707
= 5788 1
+ 17 9
+ 107 5392
= 5791 108
= 1 4447
subst 5793 4433 9 5439 4493
refl 5790
law 5795
subst 5792 9 4433 5794 5796
= 1 5791
addS 17 8
law 5799
subst 5798 5790 5787 5800 5796
subst 5789 5790 5760 5797 5801
= 5785 179
refl 5784
law 5804
subst 5803 19 20 503 5805
subst 5786 5787 5760 5802 5806
addS 18 1
law 5808
subst 5783 5784 5760 5807 5809
intro 5810
gen 5811
mp 5763 5781 5812
gen 5813
gen 5814
mp 24 5758 5815
intro 5816
+ 179 5
= 4433 5818
imp 14 5819
all 5820
= 1741 2
ind 14
+ 0 5
= 1 5824
refl 2
law 5826
subst 5825 2 1 2722 5827
subst 5215 1 2 5828 4209
mp 5822 5823 5829
= 5392 1
s 13
+ 6 17
= 1 5833
spec 11 1 503
spec 10 5 5835
refl 5818
law 5837
subst 5834 5818 5832 5836 5838
= 5392 179
refl 9
law 5841
subst 5840 8 13 503 5842
subst 5831 5832 5818 5839 5843
subst 4448 9 5818 5844 5439
intro 5845
gen 5846
mp 5821 5830 5847
gen 5848
mp 16 5817 5849
intro 5850
+ 6 179
s 4433
= 5852 5853
imp 10 5854
all 5855
+ 179 0
= 5857 4206
ind 10
+ 6 0
= 5860 1
subst 4387 1 1741 5774 4409
add0 179
law 5863
subst 5861 179 4206 5862 5864
mp 5858 5859 5865
+ 154 6
= 5867 1
s 7
s 4449
= 5870 1
s 9
s 5392
= 5873 179
refl 5872
law 5875
subst 5874 9 4433 5794 5876
= 5870 179
refl 5869
law 5879
subst 5878 7 9 503 5880
subst 5871 5872 5853 5877 5881
addS 6 1
law 5883
subst 5868 5869 5853 5882 5884
intro 5885
gen 5886
mp 5856 5866 5887
gen 5888
mp 12 5851 5889
intro 5890
+ 0 179
= 5892 179
imp 3 5893
all 5894
= 1738 0
ind 3
mp 5896 5897 1740
+ 0 6
= 5899 1
s 2
s 5824
= 5902 179
refl 5901
law 5904
subst 5903 2 1 503 5905
addS 0 1
law 5907
subst 5900 5901 179 5906 5908
intro 5909
gen 5910
mp 5895 5898 5911
mp 4 5891 5912"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → ((((n1 * n3) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((n2 * n1) = 0) → (n4 = n0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n2 * n1)) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (n2 * n1)) → False)) → False) → (((∀ n6 : Nat, (((((n2 * n1) * n6) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → ((((n1 * n5) + n6) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((n2 = 0) → (n5 = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n5) = n3) → False)) → False) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (((n1 * n3) + n6) = n0))))) → (((((n2 * n1) = 0) → (n4 = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n2 * n1))) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (n2 * n1))) ∧ (∃ n6 : Nat, ((((n2 * n1) * n6) + n4) = n0))))) → ((((n1 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (((n1 * n5) + n6) = n4))))) → (((n2 = 0) → (n5 = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n5) = n3))))))))))))))) :=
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
