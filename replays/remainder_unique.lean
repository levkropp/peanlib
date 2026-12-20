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
  peanis_table% "v n2
z
= 0 1
v n1
v n3
= 3 4
imp 2 5
s 1
v n0
+ 7 8
= 9 4
bot
imp 10 11
all 12
imp 13 11
s 0
+ 15 8
= 16 4
imp 17 11
all 18
imp 19 11
* 4 8
+ 21 0
v n4
= 22 23
imp 24 11
all 25
imp 26 11
imp 27 11
imp 20 28
imp 29 11
imp 14 30
imp 31 11
imp 6 32
imp 33 11
= 8 4
imp 2 35
s 3
+ 37 8
= 38 4
imp 39 11
all 40
imp 41 11
+ 21 3
= 43 23
imp 44 11
all 45
imp 46 11
imp 47 11
imp 42 48
imp 49 11
imp 14 50
imp 51 11
imp 36 52
imp 53 11
= 3 8
imp 54 55
imp 34 56
all 57
all 58
all 59
all 60"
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
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 107
+ 239 1
= 240 218
imp 241 89
all 242
imp 243 89
* 122 107
+ 245 17
= 246 218
imp 247 89
imp 244 248
imp 249 89
= 7 218
imp 251 89
all 252
imp 253 89
* 122 5
+ 255 1
= 256 218
imp 257 89
imp 254 258
imp 259 89
= 107 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 260 265
imp 250 266
all 267
all 268
all 269
all 270
all 271
all 272
= 17 0
imp 274 89
hyp
= 155 107
imp 277 89
all 278
imp 279 89
* 107 1
+ 281 17
= 282 122
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 240 122
imp 290 89
all 291
imp 292 89
imp 293 284
imp 294 89
= 155 122
imp 296 89
all 297
imp 298 89
* 122 1
+ 300 17
= 301 218
imp 302 89
all 303
imp 304 89
imp 305 89
imp 299 306
imp 307 89
= 107 17
imp 244 303
imp 310 89
imp 309 89
imp 99 312
= 217 218
imp 314 89
all 315
imp 316 89
+ 255 107
= 318 218
imp 319 89
imp 317 320
imp 321 89
+ 219 1
v n6
= 323 324
imp 325 89
all 326
imp 327 89
* 218 17
+ 329 122
= 330 324
imp 331 89
imp 328 332
imp 333 89
= 7 324
imp 335 89
all 336
imp 337 89
* 218 5
+ 339 1
= 340 324
imp 341 89
imp 338 342
imp 343 89
= 122 1
imp 345 89
imp 37 346
imp 347 89
imp 344 348
imp 334 349
s 324
+ 351 1
v n7
= 352 353
imp 354 89
all 355
imp 356 89
* 324 107
+ 358 218
= 359 353
imp 360 89
imp 357 361
imp 362 89
= 7 353
imp 364 89
all 365
imp 366 89
* 324 5
+ 368 1
= 369 353
imp 370 89
imp 367 371
imp 372 89
= 218 1
imp 374 89
imp 261 375
imp 376 89
imp 373 377
imp 363 378
all 379
v n8
= 240 381
imp 382 89
all 383
imp 384 89
* 353 122
+ 386 17
= 387 381
imp 388 89
imp 385 389
imp 390 89
= 7 381
imp 392 89
all 393
imp 394 89
* 353 5
+ 396 1
= 397 381
imp 398 89
imp 395 399
imp 400 89
= 122 5
imp 402 263
imp 403 89
imp 401 404
imp 391 405
all 406
all 407
v n9
= 240 409
imp 410 89
all 411
imp 412 89
* 381 107
+ 414 17
= 415 409
imp 416 89
imp 413 417
imp 418 89
= 7 409
imp 420 89
all 421
imp 422 89
* 381 5
+ 424 1
= 425 409
imp 426 89
imp 423 427
imp 428 89
imp 429 265
imp 419 430
all 431
all 432
all 433
v n10
= 246 435
imp 436 89
imp 244 437
imp 438 89
= 256 435
imp 440 89
imp 254 441
imp 442 89
imp 443 265
imp 439 444
all 445
all 446
all 447
all 448
spec 272 218 276
spec 449 122 450
spec 434 5 451
spec 408 107 452
spec 380 1 453
spec 350 17 454
mp 322 455 276
mp 311 456 276
mp 309 276 276
intro 458
intro 459
mp 313 457 460
intro 461
dne 462
intro 463
mp 244 276 276
mp 302 465 276
intro 466
mp 311 464 467
mp 309 276 468
intro 469
gen 470
mp 304 276 471
intro 472
dne 473
intro 474
mp 305 276 276
intro 476
intro 477
mp 307 276 478
intro 479
dne 480
mp 305 475 481
intro 482
mp 299 276 276
intro 484
intro 485
mp 307 276 486
intro 487
dne 488
mp 299 483 489
intro 490
= 202 122
imp 492 89
all 493
imp 494 89
= 107 0
= 5 122
imp 496 497
imp 495 308
imp 499 89
imp 498 500
mp 499 276 276
intro 502
intro 503
mp 501 276 504
intro 505
dne 506
= 0 107
imp 508 89
= 2 122
imp 510 89
all 511
imp 512 89
= 0 1
imp 514 89
imp 515 206
imp 97 516
spec 196 0 276
spec 517 107 518
spec 97 107 276
mp 513 519 520
refl 0
law 522
subst 177 0 107 276 523
mp 496 276 524
intro 525
mp 509 521 526
mp 495 507 527
mp 308 491 528
intro 529
mp 293 276 276
mp 283 531 276
intro 532
mp 295 530 533
mp 37 276 534
intro 535
gen 536
mp 285 276 537
intro 538
dne 539
intro 540
mp 286 276 276
intro 542
intro 543
mp 288 276 544
intro 545
dne 546
mp 286 541 547
intro 548
mp 280 276 276
intro 550
intro 551
mp 288 276 552
intro 553
dne 554
mp 280 549 555
intro 556
= 202 107
imp 558 89
all 559
imp 560 89
= 5 107
imp 274 562
imp 561 289
imp 564 89
imp 563 565
mp 564 276 276
intro 567
intro 568
mp 566 276 569
intro 570
dne 571
= 0 17
imp 573 89
= 2 107
imp 575 89
all 576
imp 577 89
spec 517 17 518
spec 97 17 276
mp 578 579 580
subst 177 0 17 276 523
mp 274 276 582
intro 583
mp 574 581 584
mp 561 572 585
mp 289 557 586
mp 99 276 587
intro 588
= 1 5
= 1 107
imp 274 591
= 7 107
imp 593 89
all 594
imp 595 89
+ 281 5
= 597 122
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
imp 561 604
imp 605 89
imp 592 606
mp 592 276 276
intro 608
intro 609
mp 607 276 610
intro 611
dne 612
mp 274 613 276
refl 1
law 615
subst 590 1 107 614 616
mp 563 276 276
intro 618
intro 619
mp 566 276 620
intro 621
dne 622
mp 274 623 276
subst 262 107 1 617 624
mp 99 276 625
intro 626
mp 275 589 627
intro 628
dne 629
intro 630
intro 631
gen 632
gen 633
gen 634
gen 635
intro 636
= 218 179
imp 638 89
all 639
= 202 218
imp 641 89
all 642
imp 643 89
spec 207 122 276
= 202 239
imp 646 89
all 647
imp 648 89
= 202 216
imp 650 89
all 651
imp 652 89
= 217 5
imp 654 89
all 655
imp 656 89
imp 657 206
imp 653 658
= 202 17
imp 660 89
all 661
imp 662 89
imp 103 206
imp 663 664
all 665
spec 120 51 276
spec 666 154 667
spec 659 122 668
= 202 6
imp 670 89
all 671
imp 672 89
imp 97 673
spec 161 0 276
spec 674 17 675
mp 578 676 580
mp 649 669 677
intro 465
intro 679
mp 249 276 680
intro 681
dne 682
mp 244 678 683
mp 644 645 684
= 122 17
imp 261 89
imp 686 687
imp 688 89
= 217 6
imp 690 89
all 691
imp 692 89
* 179 122
+ 694 107
= 695 324
imp 696 89
imp 693 697
imp 698 89
* 179 17
+ 700 5
= 701 324
imp 702 89
imp 159 703
imp 704 89
= 108 218
imp 706 89
all 707
imp 708 89
+ 218 1
= 710 107
imp 711 89
all 712
imp 713 89
+ 324 1
= 715 5
imp 716 89
all 717
imp 718 89
= 8 324
imp 720 89
all 721
imp 722 89
imp 723 374
imp 719 724
spec 200 122 276
spec 725 17 726
= 240 154
imp 728 89
all 729
imp 730 89
* 6 107
+ 732 17
= 733 353
+ 58 122
= 735 353
= 8 122
imp 737 89
all 738
imp 739 89
imp 736 740
imp 734 741
imp 731 742
= 217 239
imp 744 89
all 745
imp 746 89
* 154 5
+ 748 107
= 749 381
* 154 1
+ 751 218
= 752 381
imp 753 190
imp 750 754
imp 747 755
all 756
= 323 216
imp 758 89
all 759
imp 760 89
* 239 5
+ 762 122
= 763 409
* 239 1
+ 765 17
= 766 409
imp 767 190
imp 764 768
imp 761 769
all 770
all 771
= 225 435
= 228 435
imp 774 190
imp 773 775
imp 223 776
all 777
all 778
all 779
v n11
= 225 781
= 228 781
imp 783 190
imp 782 784
imp 223 785
all 786
all 787
all 788
all 789
spec 237 324 276
spec 790 1 791
spec 780 5 792
spec 772 107 793
spec 757 17 794
spec 743 122 795
mp 159 796 276
mp 702 797 276
mp 696 798 276
mp 714 727 799
= 323 154
imp 801 89
all 802
imp 803 89
* 6 218
+ 805 122
= 806 353
+ 58 17
= 808 353
imp 809 723
imp 807 810
imp 804 811
= 352 239
imp 813 89
all 814
imp 815 89
+ 748 218
= 817 381
+ 751 107
= 819 381
imp 820 190
imp 818 821
imp 816 822
all 823
s 353
+ 825 1
= 826 216
imp 827 89
all 828
imp 829 89
+ 762 324
= 831 409
imp 832 768
imp 830 833
all 834
all 835
spec 780 107 792
spec 836 5 837
spec 824 122 838
spec 812 17 839
mp 693 840 276
mp 696 841 276
mp 702 842 276
mp 709 800 843
mp 686 276 844
+ 694 5
= 695 846
+ 1 122
= 848 42
imp 849 686
+ 1 218
= 851 13
= 218 5
imp 852 853
all 854
spec 46 107 276
spec 855 5 856
spec 850 694 857
= 806 1
= 353 1
= 733 808
= 1 218
refl 122
law 863
subst 862 122 17 844 864
refl 701
law 866
subst 861 17 122 865 867
= 1 733
subst 869 701 324 276 867
subst 860 701 846 868 870
subst 859 324 846 871 276
mp 847 858 872
mp 261 845 873
intro 874
intro 875
mp 702 276 276
intro 877
intro 878
mp 704 276 879
intro 880
dne 881
mp 702 876 882
intro 883
mp 159 276 276
intro 885
intro 886
mp 704 276 887
intro 888
dne 889
mp 159 884 890
intro 891
= 240 5
imp 893 89
all 894
imp 895 89
* 1 107
+ 897 17
= 898 353
imp 899 89
imp 896 900
imp 901 89
subst 902 218 179 276 276
mp 705 892 903
intro 904
mp 696 276 276
intro 906
intro 907
mp 698 276 908
intro 909
dne 910
mp 696 905 911
intro 912
mp 693 276 276
intro 914
intro 915
mp 698 276 916
intro 917
dne 918
mp 693 913 919
intro 920
= 323 5
imp 922 89
all 923
imp 924 89
* 1 218
+ 926 122
= 927 353
imp 928 89
imp 925 929
imp 930 89
subst 931 218 179 276 276
mp 699 921 932
mp 689 276 933
intro 934
gen 935
mp 640 685 936
intro 937
dne 938
intro 939
intro 940
gen 941
gen 942
gen 943
gen 944
gen 945
gen 946
mp 273 637 947
intro 948
* 219 17
+ 950 122
s 951
+ 952 1
= 953 951
imp 954 89
all 955
imp 956 89
spec 167 225 276
* 219 5
+ 959 107
+ 960 1
= 961 951
imp 962 89
all 963
imp 964 89
= 953 960
imp 966 89
all 967
imp 968 89
* 351 107
+ 970 218
s 971
+ 972 1
* 351 17
+ 974 122
= 973 975
imp 976 89
all 977
imp 978 89
+ 975 1
= 980 5
imp 981 89
all 982
imp 983 89
= 973 5
imp 985 89
all 986
imp 987 89
imp 984 988
imp 979 989
* 825 122
+ 991 324
s 992
+ 993 1
= 994 17
imp 995 89
all 996
imp 997 89
= 994 5
imp 999 89
all 1000
imp 1001 89
imp 103 1002
imp 998 1003
all 1004
s 225
spec 120 1006 276
spec 1005 228 1007
spec 990 225 1008
+ 950 219
+ 1010 1
= 1011 960
imp 1012 89
all 1013
imp 1014 89
= 953 1010
imp 1016 89
all 1017
imp 1018 89
+ 970 351
= 973 1020
imp 1021 89
all 1022
imp 1023 89
+ 1020 1
= 1025 5
imp 1026 89
all 1027
imp 1028 89
imp 1029 988
imp 1024 1030
+ 224 216
spec 1005 1032 1007
spec 1031 228 1033
+ 950 216
+ 1035 1
= 1036 1010
imp 1037 89
all 1038
imp 1039 89
= 953 1035
imp 1041 89
all 1042
imp 1043 89
+ 970 219
= 973 1045
imp 1046 89
all 1047
imp 1048 89
+ 1045 1
= 1050 5
imp 1051 89
all 1052
imp 1053 89
imp 1054 988
imp 1049 1055
+ 224 239
spec 1005 1057 1007
spec 1056 1032 1058
= 1006 1057
= 952 1
imp 1061 988
spec 105 1006 276
spec 1062 1057 1063
= 1 1035
addS 224 107
law 1066
refl 1057
law 1068
subst 1065 1057 1006 1067 1069
mp 1060 1064 1070
mp 1044 1059 1071
+ 950 1
= 1073 950
imp 1074 89
all 1075
imp 1076 89
+ 970 1
= 1078 970
imp 1079 89
all 1080
imp 1081 89
+ 970 5
= 1050 1083
imp 1084 89
all 1085
imp 1086 89
imp 925 1087
imp 1082 1088
+ 991 1
= 1090 991
imp 1091 89
all 1092
imp 1093 89
+ 991 17
+ 1095 1
+ 991 5
= 1096 1097
imp 1098 89
all 1099
imp 1100 89
imp 103 1101
imp 1094 1102
all 1103
s 381
* 1105 218
+ 1106 1
= 1107 107
imp 1108 89
all 1109
imp 1110 89
+ 1106 17
+ 1112 1
= 1113 130
imp 1114 89
all 1115
imp 1116 89
imp 103 1117
imp 1111 1118
all 1119
all 1120
spec 139 224 276
spec 1121 224 1122
spec 1104 239 1123
spec 1089 216 1124
spec 92 224 276
mp 1077 1125 1126
mp 223 1127 276
mp 1040 1072 1128
mp 1019 1034 1129
+ 959 1
= 1131 960
imp 1132 89
all 1133
imp 1134 89
= 1011 959
imp 1136 89
all 1137
imp 1138 89
= 1025 974
imp 1140 89
all 1141
imp 1142 89
+ 974 1
= 1144 5
imp 1145 89
all 1146
imp 1147 89
imp 1148 1029
imp 1143 1149
+ 991 825
+ 1151 1
= 1152 17
imp 1153 89
all 1154
imp 1155 89
= 1152 5
imp 1157 89
all 1158
imp 1159 89
imp 103 1160
imp 1156 1161
all 1162
spec 120 1032 276
spec 1163 227 1164
spec 1150 228 1165
* 219 154
+ 1167 1
= 1168 959
imp 1169 89
all 1170
imp 1171 89
= 1011 1167
imp 1173 89
all 1174
imp 1175 89
* 351 239
= 1025 1177
imp 1178 89
all 1179
imp 1180 89
+ 1177 1
= 1182 5
imp 1183 89
all 1184
imp 1185 89
imp 1186 1029
imp 1181 1187
* 216 6
spec 1163 1189 1164
spec 1188 227 1190
= 1032 1189
= 1010 1
imp 1193 1029
spec 105 1032 276
spec 1194 1189 1195
= 1 1167
mulS 216 5
law 1198
refl 1189
law 1200
subst 1197 1189 1032 1199 1201
mp 1192 1196 1202
mp 1176 1191 1203
= 323 219
imp 1205 89
all 1206
imp 1207 89
= 352 351
imp 1209 89
all 1210
imp 1211 89
* 351 5
= 1182 1213
imp 1214 89
all 1215
imp 1216 89
imp 896 1217
imp 1212 1218
= 826 825
imp 1220 89
all 1221
imp 1222 89
* 825 17
+ 1224 1
* 825 5
= 1225 1226
imp 1227 89
all 1228
imp 1229 89
imp 103 1230
imp 1223 1231
all 1232
+ 1105 1
= 1234 107
imp 1235 89
all 1236
imp 1237 89
* 1105 17
+ 1239 1
= 1240 143
imp 1241 89
all 1242
imp 1243 89
imp 103 1244
imp 1238 1245
all 1246
all 1247
spec 152 216 276
spec 1248 216 1249
spec 1233 6 1250
spec 1219 1 1251
spec 92 216 276
mp 1208 1252 1253
mp 172 1254 276
mp 1172 1204 1255
mp 1139 1166 1256
= 228 228
spec 1133 17 276
refl 228
law 1260
mp 1258 1259 1261
intro 1262
mp 1135 1257 1263
mp 1015 1130 1264
mp 969 1009 1265
= 228 225
= 960 1
imp 1268 984
spec 105 228 276
spec 1269 225 1270
= 1 951
refl 225
law 1273
subst 1272 225 218 276 1274
subst 1268 218 225 1275 276
mp 1267 1271 1276
mp 965 1266 1277
mp 957 958 1278
intro 1279
imp 190 89
spec 214 1 276
spec 213 5 1282
mp 1281 1283 276
mp 172 1280 1284
intro 1285
dne 1286
intro 1287
intro 1288
intro 1289
gen 1290
gen 1291
gen 1292
gen 1293
gen 1294
gen 1295
mp 238 949 1296
intro 1297
imp 590 89
spec 196 1 276
spec 195 5 1300
imp 116 89
= 8 107
imp 1303 89
all 1304
imp 1305 89
imp 1302 1306
spec 192 5 276
spec 1307 1 1308
mp 186 1309 276
mp 190 1301 1310
imp 262 116
spec 105 5 276
spec 1312 1 1313
subst 590 1 5 276 616
mp 99 1314 1315
mp 103 276 1316
intro 1317
mp 1299 1311 1318
intro 1319
gen 1320
gen 1321
mp 215 1298 1322
intro 1323
spec 184 1 276
imp 206 515
spec 175 0 276
spec 1326 1 1327
mp 206 1328 276
subst 590 1 0 276 616
mp 514 1329 1330
intro 1331
mp 178 1325 1332
intro 1333
gen 1334
mp 208 1324 1335
intro 1336
= 155 17
imp 1338 89
all 1339
imp 1340 89
spec 167 5 276
= 240 17
imp 1343 89
all 1344
imp 1345 89
imp 103 896
imp 1346 1347
= 217 17
imp 1349 89
all 1350
imp 1351 89
imp 103 657
imp 1352 1353
all 1354
spec 120 6 276
spec 1355 1 1356
spec 1348 5 1357
imp 263 896
imp 116 1359
spec 196 5 276
spec 1360 1 1361
mp 103 1362 276
mp 173 1363 276
mp 172 1358 1364
mp 190 1365 276
mp 1341 1342 1366
intro 1367
dne 1368
intro 1369
intro 1370
gen 1371
gen 1372
mp 201 1337 1373
intro 1374
mp 178 1325 276
= 217 107
imp 1377 89
all 1378
imp 1379 89
spec 1378 1 276
+ 216 5
= 1382 1
= 1 128
refl 130
law 1385
subst 1384 130 17 276 1386
refl 17
law 1388
subst 591 17 130 1387 1389
= 1382 123
= 1 17
refl 5
law 1393
subst 1392 5 179 276 1394
+ 1 107
+ 51 1396
+ 107 179
+ 122 6
= 1 1399
= 1399 1
+ 107 202
+ 51 5
+ 122 1403
= 1404 1
+ 51 108
+ 122 5
+ 51 1407
= 1408 202
= 123 848
spec 15 107 276
spec 1410 1 1411
refl 1406
law 1413
subst 1409 108 1396 1412 1414
+ 122 202
+ 51 123
= 1416 1417
+ 218 8
+ 5 710
= 1419 1420
all 1421
spec 34 107 276
spec 1422 51 1423
spec 1418 1 1424
subst 1405 1406 1397 1415 1425
= 1399 123
= 6 1
+ 1 51
spec 15 1 276
spec 14 51 1430
+ 5 51
= 1 1432
= 1432 1
+ 1 0
s 1435
+ 5 0
s 1437
= 1438 179
add0 1
law 1440
refl 1436
law 1442
subst 1439 1435 1 1441 1443
addS 1 0
law 1445
subst 1434 1436 179 1444 1446
refl 1429
law 1448
subst 1433 1429 179 1447 1449
subst 1428 1429 202 1431 1450
refl 1398
law 1452
subst 1427 179 202 1451 1453
subst 1401 1402 1397 1426 1454
subst 1400 1398 1397 1455 1453
+ 51 107
+ 1457 1
+ 51 122
+ 1459 5
= 1460 1
+ 1459 1
= 1462 1417
+ 1403 1
+ 51 8
= 1464 1465
all 1466
spec 23 51 276
spec 1467 107 1468
spec 1463 1 1469
subst 1461 1406 1397 1415 1470
= 1382 13
= 216 1
+ 107 51
spec 1410 51 1411
+ 122 51
= 1 1476
= 1476 1
+ 107 0
s 1479
+ 122 0
s 1481
= 1482 179
add0 107
law 1484
refl 1480
law 1486
subst 1483 1479 107 1485 1487
addS 107 0
law 1489
subst 1478 1480 239 1488 1490
refl 1474
law 1492
subst 1477 1474 239 1491 1493
subst 1473 1474 1457 1475 1494
refl 240
law 1496
subst 1472 239 1457 1495 1497
subst 1383 1458 1397 1471 1498
subst 1383 1397 1398 1456 1499
subst 1391 179 5 1395 1500
subst 1383 130 17 1390 1501
mp 1343 1381 1502
intro 1503
mp 1380 276 1504
intro 1505
gen 1506
mp 182 1376 1507
intro 1508
dne 1509
mp 1346 276 1510
intro 1511
= 107 1
= 107 108
= 1 1479
+ 17 0
add0 17
law 1517
refl 1516
law 1519
subst 1515 1516 17 1518 1520
subst 1514 0 1 1330 1521
subst 1513 25 5 276 1522
mp 37 276 1523
intro 1524
dne 1525
mp 1346 276 1526
intro 1527
mp 178 1512 1528
intro 1529
dne 1530
mp 1346 276 1531
intro 1532
gen 1533
mp 102 276 1534
intro 1535
dne 1536
intro 1537
intro 1538
gen 1539
gen 1540
mp 197 1375 1541
intro 1542
imp 172 89
= 8 154
imp 1545 89
all 1546
imp 1547 89
imp 1544 1548
all 1549
imp 192 1550
all 1551
imp 97 89
= 8 0
imp 1554 89
all 1555
imp 1556 89
imp 1553 1557
all 1558
ind 192
spec 97 1 276
mp 97 276 1561
intro 1562
dne 1563
intro 1564
gen 1565
mp 1559 1560 1566
= 25 239
imp 1568 89
all 1569
imp 1570 89
= 8 216
imp 1572 89
all 1573
imp 1574 89
spec 161 1 276
spec 160 17 1576
= 123 5
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1582 740
spec 1583 1 276
imp 1581 693
spec 161 17 276
spec 1585 1 1586
mp 116 1587 276
subst 657 179 5 1395 1588
mp 1346 276 1589
intro 1590
mp 1302 1584 1591
mp 1306 1577 1592
subst 1575 179 5 1395 1593
mp 1571 276 1594
intro 1595
gen 1596
mp 182 1376 1597
intro 1598
dne 1599
mp 1548 276 1600
intro 1601
= 8 239
imp 1603 89
all 1604
imp 1605 89
spec 97 6 276
subst 1606 0 1 1330 1607
mp 1548 276 1608
intro 1609
mp 178 1602 1610
intro 1611
dne 1612
intro 1613
gen 1614
intro 1615
gen 1616
mp 1552 1567 1617
mp 193 1543 1618
intro 1619
= 179 0
imp 1621 89
= 6 179
imp 1623 89
all 1624
imp 1625 89
imp 1622 1626
imp 184 1627
all 1628
= 0 0
imp 1630 89
= 0 179
imp 1632 89
all 1633
imp 1634 89
imp 1631 1635
ind 184
mp 1630 276 523
intro 1638
dne 1639
intro 1640
mp 1636 1637 1641
= 179 179
spec 1624 1 276
refl 179
law 1645
mp 1643 1644 1646
intro 1647
intro 1648
intro 1649
gen 1650
mp 1629 1642 1651
mp 185 1620 1652
intro 1653
mp 172 1358 276
spec 105 1 276
spec 104 5 1656
subst 1392 5 1 276 1394
mp 590 1657 1658
mp 190 1655 1659
mp 1341 1342 1660
intro 1661
intro 1662
gen 1663
gen 1664
mp 176 1654 1665
intro 1666
nz 1
law 1668
+ 5 179
= 1670 1437
+ 1 6
= 1672 1435
= 6 0
imp 1673 1674
+ 1 154
= 1676 13
= 154 5
imp 1677 1678
all 1679
spec 46 179 276
spec 1680 0 1681
spec 1675 5 1682
+ 17 6
= 1684 1
+ 154 5
= 1686 1
= 1 1516
add0 5
law 1689
refl 1437
law 1691
subst 1688 1437 5 1690 1692
subst 1687 5 1437 1693 276
+ 51 13
= 1 1686
+ 51 17
+ 1697 5
= 1698 1
+ 51 18
= 1700 202
= 25 42
spec 15 5 276
spec 1702 1 1703
refl 1465
law 1705
subst 1701 8 13 1704 1706
+ 1697 1
+ 51 25
= 1708 1709
spec 1467 5 1468
spec 1710 1 1711
subst 1699 1465 1695 1707 1712
= 1686 13
= 154 1
spec 1702 51 1703
+ 17 51
= 1 1717
= 1717 1
s 1516
= 1720 179
refl 1438
law 1722
subst 1721 1437 5 1690 1723
addS 5 0
law 1725
subst 1719 1438 6 1724 1726
refl 1432
law 1728
subst 1718 1432 6 1727 1729
subst 1715 1432 1403 1716 1730
refl 7
law 1732
subst 1714 6 1403 1731 1733
subst 1687 1464 1695 1713 1734
subst 1696 7 1695 1735 1733
+ 5 202
+ 17 1403
= 1738 1
+ 17 202
= 1740 1709
+ 107 8
+ 5 108
= 1742 1743
all 1744
spec 34 5 276
spec 1745 51 1746
spec 1741 1 1747
subst 1739 1465 1695 1707 1748
= 1684 25
refl 1670
law 1751
subst 1750 179 202 1451 1752
subst 1685 1737 1695 1749 1753
subst 1685 1695 7 1736 1754
subst 1685 7 1437 1694 1755
mp 1671 1683 1756
mp 1621 1669 1757
mp 89 276 1758
intro 1759
gen 1760
mp 165 276 1761
intro 1762
dne 1763
intro 1764
gen 1765
mp 168 1667 1766
intro 1767
spec 729 1 276
+ 239 5
= 1770 179
= 1 130
refl 25
law 1773
subst 1772 25 5 276 1774
subst 1392 5 25 1775 1394
= 1770 1
+ 51 42
s 25
s 130
= 1 1780
= 1780 1
+ 42 51
+ 5 107
+ 1784 51
= 1785 1
+ 1 1697
= 1737 1465
spec 34 1 276
spec 33 51 1789
spec 1788 17 1790
+ 1 1717
+ 5 1474
= 1793 8
= 108 1396
spec 15 17 276
spec 1795 51 1796
refl 1792
law 1798
subst 1794 1717 1697 1797 1799
+ 1784 1
= 1801 1743
spec 23 1 276
spec 22 17 1803
spec 1802 51 1804
subst 1786 1792 1787 1800 1805
subst 1786 1787 1778 1791 1806
s 42
= 1 1785
+ 42 0
s 1810
+ 1784 0
s 1812
= 1813 179
add0 42
law 1815
refl 1811
law 1817
subst 1814 1810 42 1816 1818
addS 42 0
law 1820
subst 1786 1811 1808 1819 1821
refl 1783
law 1823
subst 1809 1783 1808 1822 1824
= 1780 179
spec 1795 1 1796
refl 1779
law 1828
subst 1826 25 42 1827 1829
subst 1782 1808 1783 1825 1830
subst 1782 1783 1778 1807 1831
subst 1781 1779 1778 1832 1829
+ 1457 5
= 1834 1
+ 51 130
= 1836 202
refl 1709
law 1838
subst 1837 25 42 1827 1839
= 1458 1406
spec 1467 17 1468
spec 1841 1 1842
subst 1835 1709 1778 1840 1843
= 1770 13
= 239 1
= 1 1474
= 1474 1
= 1480 179
refl 1720
law 1850
subst 1849 1516 17 1518 1851
addS 17 0
law 1853
subst 1848 1720 154 1852 1854
refl 1717
law 1856
subst 1847 1717 154 1855 1857
subst 1846 1717 1697 1797 1858
refl 155
law 1860
subst 1845 154 1697 1859 1861
subst 1777 1708 1778 1844 1862
subst 1777 1778 1779 1833 1863
subst 1771 25 5 1776 1864
mp 156 1769 1865
intro 1866
mp 731 276 1867
intro 1868
gen 1869
mp 102 276 1870
intro 1871
dne 1872
intro 1873
gen 1874
gen 1875
mp 162 1768 1876
intro 1877
* 218 107
+ 1879 1
= 1880 141
imp 1881 89
all 1882
imp 1883 89
* 324 122
+ 1885 1
= 1886 1879
imp 1887 89
all 1888
imp 1889 89
* 5 107
+ 1891 300
+ 1879 1892
= 1893 141
spec 1888 1892 276
* 17 122
+ 1896 64
+ 1885 1897
= 1898 897
+ 218 5
+ 324 17
= 1 1901
refl 1900
law 1903
subst 1902 1900 122 276 1904
subst 862 122 1900 1905 864
* 1901 5
+ 1896 1907
+ 1885 1908
* 1901 1
= 1909 1910
= 1 1407
refl 108
law 1913
subst 1912 108 17 276 1914
subst 591 17 108 1915 1389
= 1909 1
* 107 218
+ 1891 1918
+ 926 1919
+ 64 1920
* 1900 108
* 1901 1407
= 1 1923
= 1923 1
+ 5 218
* 1926 1396
+ 17 324
+ 5 122
* 1928 1929
= 1930 1
+ 64 1891
+ 926 1918
+ 1932 1933
* 5 17
+ 1935 1896
* 5 324
* 122 324
+ 1937 1938
+ 1936 1939
= 1940 1
+ 1891 1933
+ 64 1942
+ 1896 1939
+ 1935 1944
+ 1935 1
= 1945 1946
+ 1937 1
+ 1896 1948
+ 1896 1
+ 1937 1950
= 1949 1951
+ 1918 8
+ 1918 1
+ 5 1954
= 1953 1955
all 1956
spec 34 1891 276
spec 1957 926 1958
spec 1952 1918 1959
refl 1943
law 1961
subst 1947 1942 1920 1960 1962
+ 1936 1
+ 1935 1950
= 1964 1965
* 17 107
+ 1967 5
+ 1968 1
+ 1967 8
= 1969 1970
all 1971
spec 23 64 276
spec 1972 1891 1973
spec 1966 1933 1974
subst 1941 1943 1921 1963 1975
* 5 1396
* 218 1396
+ 1977 1978
* 17 1929
* 324 1929
+ 1980 1981
= 1982 1
+ 1932 1978
+ 1936 1981
= 1985 1964
= 1981 1
* 218 1
+ 1988 1879
+ 368 1885
= 1990 1
+ 926 1879
+ 1937 1885
= 1993 1948
* 324 1
* 1 324
= 1995 1996
spec 66 218 276
spec 1997 107 1998
refl 1992
law 2000
subst 1994 1879 1918 1999 2001
+ 1 1885
= 1990 2003
spec 1997 1 1998
refl 1989
law 2006
subst 2004 1988 926 2005 2007
subst 1991 1992 1933 2002 2008
* 324 8
+ 368 1995
= 2010 2011
* 353 8
* 353 1
+ 396 2014
= 2013 2015
all 2016
spec 74 218 276
spec 2017 1 2018
spec 2012 107 2019
subst 1987 1989 1933 2009 2020
refl 1984
law 2022
subst 1986 1978 1933 2021 2023
+ 1 1981
= 1982 2025
= 1980 1
+ 59 1891
+ 69 1896
+ 1 1896
= 2029 2030
* 1 17
= 70 2032
spec 66 5 276
spec 2033 1 2034
refl 2028
law 2036
subst 2031 59 64 2035 2037
* 107 8
+ 143 281
= 2039 2040
all 2041
spec 74 5 276
spec 2042 1 2043
spec 72 107 2044
subst 2027 2028 1932 2038 2045
refl 1979
law 2047
subst 2026 1977 1932 2046 2048
subst 1983 1984 1934 2024 2049
* 1928 1
+ 70 1995
= 2051 2052
* 130 1
+ 281 59
= 2054 2055
all 2056
spec 80 5 276
spec 2057 218 2058
spec 2053 1396 2059
subst 1931 1979 1934 2050 2060
subst 1931 1934 1921 1976 2061
* 1926 108
* 1928 1407
= 2064 2051
refl 2063
law 2066
subst 2065 108 1396 1412 2067
* 1 1407
= 1923 2069
+ 1 324
= 715 2071
spec 15 218 276
spec 2072 5 2073
refl 1922
law 2075
subst 2070 1900 1926 2074 2076
subst 1925 2063 1927 2068 2077
subst 1925 1927 1921 2062 2078
subst 1924 1922 1921 2079 2076
+ 926 1891
+ 64 2081
+ 1918 2082
+ 1937 1896
+ 1935 2084
+ 1938 2085
= 2086 1
+ 1918 2081
+ 64 2088
+ 1938 2084
+ 1935 2090
= 2091 1946
= 2090 1
+ 1918 1891
+ 926 2094
+ 1938 1896
+ 1937 2096
= 2097 1948
+ 1938 1
+ 1 1938
= 2099 2100
spec 15 1918 276
spec 2101 1891 2102
refl 2095
law 2104
subst 2098 2094 1919 2103 2105
+ 1938 1948
+ 1937 2099
= 2107 2108
* 218 353
+ 2110 8
+ 2110 1
+ 5 2112
= 2111 2113
all 2114
spec 34 1918 276
spec 2115 926 2116
spec 2109 1891 2117
subst 2093 2095 1920 2106 2118
refl 2089
law 2120
subst 2092 2088 1920 2119 2121
+ 1938 1946
+ 1935 2099
= 2123 2124
spec 2115 64 2116
spec 2125 2081 2126
subst 2087 2089 1921 2122 2127
* 1900 1
+ 1891 2129
+ 1918 2130
+ 1938 1908
= 2132 2099
= 1908 1
+ 64 926
+ 1891 2135
+ 1935 1937
+ 1896 2137
= 2138 1
+ 1891 926
+ 64 2140
+ 1896 1937
+ 1935 2142
= 2143 1946
= 1950 2030
spec 15 1891 276
spec 2145 926 2146
refl 2141
law 2148
subst 2144 2140 2081 2147 2149
+ 1896 1946
= 2151 1965
spec 1957 64 1958
spec 2152 926 2153
subst 2139 2141 2082 2150 2154
= 1908 1950
= 1907 1
* 1926 1
* 1928 5
= 2159 1
+ 59 1988
+ 69 368
= 2162 1
+ 64 1988
+ 1935 368
= 2165 1946
refl 2164
law 2167
subst 2166 1988 926 2005 2168
+ 1 368
= 2162 2170
refl 2161
law 2172
subst 2171 59 64 2035 2173
subst 2163 2164 2135 2169 2174
spec 2053 1 2059
subst 2160 2161 2135 2175 2176
= 1907 64
refl 2129
law 2179
subst 2178 1900 1926 2074 2180
subst 2157 2158 2135 2177 2181
refl 2130
law 2183
subst 2156 2129 2135 2182 2184
subst 2134 2136 2082 2155 2185
refl 2131
law 2187
subst 2133 2130 2082 2186 2188
+ 1 1908
= 1909 2190
+ 1879 2130
refl 2192
law 2193
subst 2191 1879 1918 1999 2194
subst 1917 2131 2083 2189 2195
subst 1917 2083 1921 2128 2196
subst 1917 1921 1922 2080 2197
subst 1911 108 17 1916 2198
subst 1899 1900 122 1906 2199
mp 1894 1895 2200
intro 2201
mp 1890 276 2202
intro 2203
gen 2204
mp 111 276 2205
intro 2206
dne 2207
mp 1884 276 2208
intro 2209
gen 2210
mp 126 276 2211
intro 2212
dne 2213
intro 2214
intro 2215
gen 2216
gen 2217
gen 2218
gen 2219
mp 153 1878 2220
intro 2221
+ 218 107
+ 2223 1
= 2224 128
imp 2225 89
all 2226
imp 2227 89
+ 324 122
+ 2229 1
= 2230 2223
imp 2231 89
all 2232
imp 2233 89
+ 2223 8
= 2235 128
spec 2232 8 276
+ 2229 18
= 2238 1396
+ 1901 1
= 2238 2240
= 2238 1
+ 107 218
+ 5 2243
+ 1 2244
+ 1900 108
+ 1901 1407
= 1 2247
= 2247 1
+ 1926 1396
+ 1928 1929
= 2251 1
+ 1 2243
+ 5 2253
spec 1745 1 1746
spec 32 2243 2255
+ 218 1396
+ 5 2257
+ 324 1929
+ 17 2259
= 2260 25
= 2259 1
+ 1 2223
+ 5 2229
= 2264 8
spec 2072 107 2073
refl 2263
law 2267
subst 2265 2223 2243 2266 2268
+ 324 8
+ 5 715
= 2270 2271
+ 353 8
+ 353 1
+ 5 2274
= 2273 2275
all 2276
spec 34 218 276
spec 2277 1 2278
spec 2272 107 2279
subst 2262 2263 2253 2269 2280
refl 2258
law 2282
subst 2261 2257 2253 2281 2283
+ 1928 1
+ 17 715
= 2285 2286
+ 130 1
= 2288 1742
all 2289
spec 23 5 276
spec 2290 218 2291
spec 2287 1396 2292
subst 2252 2258 2254 2284 2293
subst 2252 2254 2245 2256 2294
+ 1926 108
+ 1928 1407
= 2297 2285
refl 2296
law 2299
subst 2298 108 1396 1412 2300
+ 1 1407
= 2247 2302
refl 2246
law 2304
subst 2303 1900 1926 2074 2305
subst 2249 2296 2250 2301 2306
subst 2249 2250 2245 2295 2307
subst 2248 2246 2245 2308 2305
+ 2243 13
+ 122 324
+ 5 17
+ 2311 2312
= 2313 1
+ 1 1926
+ 107 2315
+ 5 1928
+ 122 2317
= 2318 1
+ 107 1926
+ 1 2320
+ 122 1928
+ 5 2322
= 2323 8
+ 122 25
+ 17 123
= 2325 2326
spec 1422 5 1423
spec 2327 218 2328
refl 2321
law 2330
subst 2324 2320 2244 2329 2331
+ 122 8
+ 5 123
= 2333 2334
spec 1422 1 1423
spec 2335 1926 2336
subst 2319 2321 2245 2332 2337
+ 218 13
+ 107 2339
+ 324 2312
+ 122 2341
= 2342 123
= 2341 1
+ 1 1900
+ 5 1901
= 2346 8
refl 2345
law 2348
subst 2347 1900 1926 2074 2349
spec 2272 5 2279
subst 2344 2345 2315 2350 2351
refl 2340
law 2353
subst 2343 2339 2315 2352 2354
+ 2311 1
+ 122 715
= 2356 2357
+ 1900 1
= 2359 1419
all 2360
spec 23 107 276
spec 2361 218 2362
spec 2358 13 2363
subst 2314 2340 2316 2355 2364
subst 2314 2316 2245 2338 2365
+ 2243 8
+ 2311 18
= 2368 2356
refl 2367
law 2370
subst 2369 8 13 1704 2371
+ 1 18
= 2238 2373
refl 2235
law 2375
subst 2374 2223 2243 2266 2376
subst 2242 2367 2310 2372 2377
subst 2242 2310 2245 2366 2378
subst 2242 2245 2246 2309 2379
subst 2241 108 17 1916 2380
subst 2239 1900 122 1906 2381
mp 2236 2237 2382
intro 2383
mp 2234 276 2384
intro 2385
gen 2386
mp 111 276 2387
intro 2388
dne 2389
mp 2228 276 2390
intro 2391
gen 2392
mp 126 276 2393
intro 2394
dne 2395
intro 2396
intro 2397
gen 2398
gen 2399
gen 2400
gen 2401
mp 140 2222 2402
intro 2403
= 123 17
imp 2405 89
all 2406
imp 2407 89
= 2333 17
spec 712 8 276
+ 218 18
= 2411 1
= 2411 13
= 1 122
+ 218 17
= 1 2415
refl 1407
law 2417
subst 2416 1407 107 276 2418
refl 107
law 2420
subst 2414 107 1407 2419 2421
+ 1 1929
+ 1407 1
+ 2415 5
= 1 2425
= 2425 1
+ 1929 1
+ 17 218
+ 2429 5
= 2430 1
+ 5 848
spec 32 122 2255
+ 17 1900
= 2434 25
= 710 851
spec 15 122 276
spec 2436 1 2437
refl 2334
law 2439
subst 2435 123 848 2438 2440
+ 2429 1
+ 17 710
= 2442 2443
spec 2290 122 2291
spec 2444 1 2445
subst 2431 2334 2432 2441 2446
subst 2431 2432 2423 2433 2447
= 2425 13
spec 2436 5 2437
refl 2424
law 2451
subst 2449 1407 1929 2450 2452
subst 2427 2428 2423 2448 2453
subst 2426 2424 2423 2454 2452
+ 122 13
+ 218 2312
= 2457 1
+ 5 2415
= 2459 8
refl 2302
law 2461
subst 2460 1407 1929 2450 2462
all 2272
spec 34 122 276
spec 2464 1 2465
spec 1421 5 2466
subst 2458 2302 2423 2463 2467
= 2411 710
refl 2333
law 2470
subst 2469 8 13 1704 2471
subst 2412 2456 2423 2468 2472
subst 2412 2423 2424 2455 2473
subst 2413 1407 107 2422 2474
subst 2412 108 17 1916 2475
mp 2409 2410 2476
intro 2477
mp 714 276 2478
intro 2479
gen 2480
mp 111 276 2481
intro 2482
dne 2483
mp 2408 276 2484
intro 2485
gen 2486
mp 111 276 2487
intro 2488
dne 2489
intro 2490
intro 2491
gen 2492
gen 2493
gen 2494
mp 121 2404 2495
intro 2496
= 1437 1
spec 101 0 276
= 1516 1
subst 2500 5 1 276 1690
mp 2498 2499 2501
intro 2502
intro 2503
gen 2504
gen 2505
mp 106 2497 2506
intro 2507
spec 95 1 276
spec 3 1 276
mp 3 2509 2510
intro 2511
gen 2512
mp 98 2508 2513
intro 2514
= 1435 1
spec 90 0 276
mp 2516 2517 1441
intro 2518
gen 2519
mp 93 2515 2520
intro 2521
* 69 179
* 5 179
* 17 2524
= 2523 2525
imp 84 2526
all 2527
* 59 0
* 1 0
* 5 2530
= 2529 2531
ind 84
* 69 0
= 2534 1
* 5 0
* 17 0
= 2537 70
= 1 2536
mul0 1
law 2540
refl 2530
law 2542
subst 2539 2530 0 2541 2543
refl 2536
law 2545
subst 2538 0 2530 2544 2546
= 1 2537
mul0 5
law 2549
subst 2548 2536 0 2550 2546
subst 514 2536 2531 2547 2551
mul0 59
law 2553
subst 2535 0 2531 2552 2554
mp 2532 2533 2555
* 107 17
* 2557 6
= 2558 1
+ 82 69
* 2557 5
+ 2561 2557
= 2562 1
+ 83 69
* 107 69
+ 2565 2557
= 2566 1
+ 59 5
* 17 2568
+ 69 17
* 107 2570
= 2571 281
* 17 6
= 1 2573
mulS 5 1
law 2575
refl 2524
law 2577
subst 2574 2524 2568 2576 2578
refl 2569
law 2580
subst 2572 2568 2524 2579 2581
= 1 2571
+ 69 1
* 107 2584
+ 2565 281
= 2585 2586
* 122 8
+ 255 300
= 2588 2589
all 2590
spec 74 17 276
spec 2591 59 2592
spec 2587 5 2593
subst 2583 2569 2564 2594 2581
subst 2567 2569 2525 2582 2595
+ 1 2557
= 2562 2597
refl 2560
law 2599
subst 2598 82 83 276 2600
subst 2563 2564 2525 2596 2601
mulS 69 1
law 2603
subst 2559 2560 2525 2602 2604
intro 2605
gen 2606
mp 2528 2556 2607
gen 2608
gen 2609
mp 87 2522 2610
intro 2611
+ 107 17
* 2613 5
= 2614 1
* 1 18
* 5 2613
= 2617 1
+ 2032 64
+ 1891 1935
= 2620 1
+ 70 64
+ 143 1935
+ 143 1
= 2623 2624
spec 66 1 276
spec 65 5 2626
refl 2622
law 2628
subst 2625 64 59 2627 2629
+ 1 1935
= 2620 2631
spec 65 17 2626
refl 2619
law 2634
subst 2632 2032 70 2633 2635
subst 2621 2622 77 2630 2636
* 5 108
+ 1891 59
= 2638 2639
spec 74 1 276
spec 73 17 2641
spec 2640 5 2642
subst 2618 2619 77 2637 2643
* 2613 1
* 1 2613
= 2645 2646
spec 66 18 276
spec 2647 1 2648
subst 2615 2616 77 2644 2649
gen 2650
gen 2651
gen 2652
mp 81 2612 2653
intro 2654
* 17 1670
* 17 179
+ 69 2657
= 2656 2658
imp 72 2659
all 2660
* 5 1435
+ 59 2536
= 2662 2663
ind 72
* 17 1437
= 2666 1
= 69 1
+ 59 0
+ 69 0
= 2670 2584
refl 2669
law 2672
subst 2671 0 2536 2551 2673
= 1 2670
add0 59
law 2676
subst 2675 2669 59 2677 2673
subst 2668 2669 2663 2674 2678
= 2666 70
refl 2662
law 2681
subst 2680 1435 1 1441 2682
subst 2667 59 2663 2679 2683
mp 2664 2665 2684
* 107 1684
= 2686 1
* 17 9
s 18
* 107 2689
= 2690 1
+ 68 17
* 107 18
+ 2693 107
= 2694 1
+ 71 17
+ 2557 143
+ 2697 107
= 2698 1
+ 70 17
+ 69 2700
+ 143 107
+ 2557 2702
+ 2557 1
= 2703 2704
* 107 6
= 1 2706
mulS 17 1
law 2708
refl 2657
law 2710
subst 2707 2657 2700 2709 2711
refl 2701
law 2713
subst 2705 2700 2657 2712 2714
+ 2697 1
+ 2557 2624
= 2716 2717
+ 245 5
+ 2719 1
+ 245 8
= 2720 2721
all 2722
spec 23 69 276
spec 2723 70 2724
spec 2718 17 2725
subst 2699 2701 2658 2715 2726
= 2694 1396
refl 2692
law 2729
subst 2728 68 71 276 2730
subst 2695 2696 2658 2727 2731
mulS 17 8
law 2733
subst 2691 2692 2658 2732 2734
= 2686 281
addS 5 1
law 2737
refl 2656
law 2739
subst 2736 1670 9 2738 2740
subst 2687 2688 2658 2735 2741
intro 2742
gen 2743
mp 2661 2685 2744
gen 2745
gen 2746
mp 75 2655 2747
intro 2748
* 179 5
= 2524 2750
imp 65 2751
all 2752
= 2530 48
ind 65
= 2536 1
* 0 5
= 1 2757
spec 49 1 276
refl 48
law 2760
subst 2758 48 0 2759 2761
subst 2756 0 48 2762 2541
mp 2754 2755 2763
= 2573 1
= 2570 1
+ 64 5
* 6 17
= 1 2768
spec 62 1 276
spec 61 5 2770
refl 2750
law 2772
subst 2769 2750 2767 2771 2773
= 2570 42
refl 2568
law 2776
subst 2775 59 64 276 2777
subst 2766 2767 2750 2774 2778
subst 2765 2568 2750 2779 2576
intro 2780
gen 2781
mp 2753 2764 2782
gen 2783
mp 67 2749 2784
intro 2785
* 6 179
+ 2524 179
= 2787 2788
imp 61 2789
all 2790
* 179 0
+ 2530 0
= 2792 2793
ind 61
* 6 0
= 2796 1
+ 2536 0
= 1 2798
add0 2530
law 2800
refl 2793
law 2802
subst 2799 2793 2530 2801 2803
subst 514 2530 2793 2804 2544
mul0 179
law 2806
subst 2797 0 2793 2805 2807
mp 2794 2795 2808
* 154 6
= 2810 1
+ 58 6
+ 748 154
= 2813 1
+ 60 6
+ 69 5
+ 2816 154
= 2817 1
+ 60 5
s 2819
+ 2816 17
s 2821
= 2822 1
+ 2568 1
s 2824
+ 2570 5
s 2826
= 2827 1
+ 2568 179
+ 2570 6
= 2830 1672
refl 2829
law 2832
subst 2831 2568 2524 2579 2833
= 1 2830
addS 2568 1
law 2836
subst 2835 2829 2825 2837 2833
subst 2828 2829 2788 2834 2838
= 2822 179
+ 2816 1
+ 2584 5
= 2841 2842
+ 2557 5
+ 2844 1
+ 2704 5
= 2845 2846
all 2847
spec 29 59 276
spec 2848 1 2849
spec 2843 5 2850
refl 2820
law 2852
subst 2840 2819 2824 2851 2853
subst 2823 2825 2788 2839 2854
addS 60 5
law 2856
subst 2818 2820 2788 2855 2857
= 2813 1676
refl 2812
law 2860
subst 2859 58 60 276 2861
subst 2814 2815 2788 2858 2862
mulS 6 1
law 2864
subst 2811 2812 2788 2863 2865
intro 2866
gen 2867
mp 2791 2809 2868
gen 2869
mp 63 2786 2870
intro 2871
* 51 179
= 2873 179
imp 56 2874
all 2875
* 51 0
= 2877 0
ind 56
mul0 51
law 2880
mp 2878 2879 2881
* 51 6
= 2883 1
+ 55 51
* 51 5
+ 2886 51
= 2887 1
+ 55 0
s 2889
+ 2886 0
s 2891
= 2892 1
s 55
s 2886
= 2895 179
refl 2894
law 2897
subst 2896 55 1 276 2898
= 2892 179
add0 55
law 2901
refl 2890
law 2903
subst 2900 2889 55 2902 2904
subst 2893 2894 179 2899 2905
addS 55 0
law 2907
subst 2888 2890 179 2906 2908
mulS 51 1
law 2910
subst 2884 2885 179 2909 2911
intro 2912
gen 2913
mp 2876 2882 2914
mp 57 2872 2915
intro 2916
* 5 51
= 2918 1
+ 2530 1
+ 2536 5
= 2921 1
= 2921 13
refl 2920
law 2924
subst 2923 2530 0 2541 2925
subst 2922 2 1 2510 2926
mulS 1 0
law 2928
subst 2919 2920 1 2927 2929
gen 2930
mp 54 2917 2931
intro 2932
* 0 179
= 2934 0
imp 49 2935
all 2936
* 0 0
= 2938 0
ind 49
mul0 0
law 2941
mp 2939 2940 2942
* 0 6
= 2944 1
+ 48 0
+ 2757 0
= 2947 1
add0 48
law 2949
subst 2948 48 0 276 2950
mulS 0 1
law 2952
subst 2945 2946 0 2951 2953
intro 2954
gen 2955
mp 2937 2943 2956
mp 50 2933 2957
intro 2958
= 108 25
imp 2960 309
= 123 8
imp 2962 402
all 2963
spec 40 17 276
spec 2964 5 2965
spec 2961 1 2966
= 130 1
= 1784 1
spec 14 5 1430
subst 2969 13 8 2970 276
subst 2968 42 8 2971 1827
mp 36 2967 2972
intro 2973
gen 2974
gen 2975
gen 2976
mp 47 2959 2977
intro 2978
+ 17 179
= 2980 1670
imp 2981 37
imp 38 2982
all 2983
= 1437 1435
imp 2985 99
ind 38
subst 2500 1435 1 1441 276
subst 262 1437 1 2988 1693
intro 2989
mp 2986 2987 2990
= 1779 9
inj 25 8
law 2993
+ 107 6
= 2995 1
subst 2996 1670 9 2738 276
= 1 2995
addS 17 1
law 2999
refl 2980
law 3001
subst 2998 2980 1779 3000 3002
subst 1782 2980 9 2997 3003
mp 2992 2994 3004
mp 36 276 3005
intro 3006
intro 3007
gen 3008
mp 2984 2991 3009
gen 3010
gen 3011
mp 41 2979 3012
intro 3013
+ 107 18
= 3015 1
+ 2613 5
= 3017 1
+ 2312 1
+ 17 107
+ 3020 1
+ 17 108
= 3021 3022
spec 2290 17 2291
spec 3023 1 3024
= 3017 13
spec 1795 5 1796
refl 19
law 3028
subst 3026 18 2312 3027 3029
subst 3018 3019 31 3025 3030
= 1 3017
+ 2613 1
+ 107 25
= 3033 3034
= 2424 2333
all 3036
spec 23 17 276
spec 3037 5 3038
spec 3035 1 3039
subst 3032 19 20 3040 3029
subst 3016 19 31 3031 3041
gen 3042
gen 3043
gen 3044
mp 35 3014 3045
intro 3046
+ 17 13
+ 130 17
= 1 3049
spec 3037 1 3038
spec 2289 5 3051
refl 26
law 3053
subst 3050 26 3048 3052 3054
= 3015 108
refl 20
law 3057
subst 3056 8 13 1704 3058
subst 3016 3048 26 3055 3059
subst 3018 20 26 3060 3040
gen 3061
gen 3062
gen 3063
mp 30 3047 3064
intro 3065
+ 18 179
+ 17 1670
= 3067 3068
imp 21 3069
all 3070
+ 8 0
+ 5 1435
= 3072 3073
ind 21
+ 18 0
= 3076 1
= 18 25
= 1 1437
refl 1435
law 3080
subst 3079 1435 1 1441 3081
refl 8
law 3083
subst 3078 1 1435 3082 3084
add0 8
law 3086
subst 3077 8 3073 3085 3087
mp 3074 3075 3088
+ 2613 6
= 3090 1
s 19
s 3017
= 3093 1
s 20
s 3015
= 3096 1
+ 17 9
+ 107 2689
= 3099 108
= 1 1684
subst 3101 1670 9 2738 1752
refl 3098
law 3103
subst 3100 9 1670 3102 3104
= 1 3099
addS 17 8
law 3107
subst 3106 3098 3095 3108 3104
subst 3097 3098 3068 3105 3109
= 3093 179
refl 3092
law 3112
subst 3111 19 20 276 3113
subst 3094 3095 3068 3110 3114
addS 18 1
law 3116
subst 3091 3092 3068 3115 3117
intro 3118
gen 3119
mp 3071 3089 3120
gen 3121
gen 3122
mp 24 3066 3123
intro 3124
+ 179 5
= 1670 3126
imp 14 3127
all 3128
= 1435 2
ind 14
+ 0 5
= 1 3132
refl 2
law 3134
subst 3133 2 1 2510 3135
subst 2498 1 2 3136 1441
mp 3130 3131 3137
= 2689 1
s 13
+ 6 17
= 1 3141
spec 11 1 276
spec 10 5 3143
refl 3126
law 3145
subst 3142 3126 3140 3144 3146
= 2689 179
refl 9
law 3149
subst 3148 8 13 276 3150
subst 3139 3140 3126 3147 3151
subst 1685 9 3126 3152 2738
intro 3153
gen 3154
mp 3129 3138 3155
gen 3156
mp 16 3125 3157
intro 3158
+ 6 179
s 1670
= 3160 3161
imp 10 3162
all 3163
+ 179 0
= 3165 1436
ind 10
+ 6 0
= 3168 1
subst 1623 1 1435 3082 1646
add0 179
law 3171
subst 3169 179 1436 3170 3172
mp 3166 3167 3173
+ 154 6
= 3175 1
s 7
s 1686
= 3178 1
s 9
s 2689
= 3181 179
refl 3180
law 3183
subst 3182 9 1670 3102 3184
= 3178 179
refl 3177
law 3187
subst 3186 7 9 276 3188
subst 3179 3180 3161 3185 3189
addS 6 1
law 3191
subst 3176 3177 3161 3190 3192
intro 3193
gen 3194
mp 3164 3174 3195
gen 3196
mp 12 3159 3197
intro 3198
+ 0 179
= 3200 179
imp 3 3201
all 3202
+ 0 0
= 3204 0
ind 3
add0 0
law 3207
mp 3205 3206 3208
+ 0 6
= 3210 1
s 2
s 3132
= 3213 179
refl 3212
law 3215
subst 3214 2 1 276 3216
addS 0 1
law 3218
subst 3211 3212 179 3217 3219
intro 3220
gen 3221
mp 3203 3209 3222
mp 4 3199 3223"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n0))))) → (n2 = n3))))))) :=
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
