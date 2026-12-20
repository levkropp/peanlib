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
v n2
s 10
v n3
+ 4 12
= 11 13
= 12 0
v n1
= 16 0
imp 15 17
s 16
+ 19 2
v n5
= 20 21
imp 22 6
all 23
imp 24 6
* 4 10
+ 26 2
= 27 12
imp 28 6
imp 25 29
imp 30 6
imp 31 6
all 32
imp 33 6
imp 9 34
imp 35 6
imp 18 36
imp 37 6
+ 21 2
* 4 16
= 39 40
imp 41 6
all 42
imp 43 6
+ 10 2
= 45 16
imp 46 6
all 47
imp 48 6
imp 44 49
imp 38 50
imp 14 51
imp 9 52
all 53
all 54
all 55
all 56
all 57"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
= 7 17
imp 193 80
all 194
imp 195 80
imp 177 196
all 197
all 198
imp 163 80
imp 200 181
all 201
all 202
+ 51 1
= 204 5
imp 205 80
all 206
imp 207 80
imp 208 174
all 209
= 204 6
imp 211 80
all 212
imp 213 80
all 214
s 98
= 7 216
imp 217 80
all 218
imp 219 80
* 216 1
+ 221 5
= 222 17
imp 223 80
all 224
imp 225 80
imp 226 80
imp 220 227
imp 228 80
imp 229 80
all 230
imp 231 80
all 232
all 233
= 7 98
imp 235 80
all 236
imp 237 80
+ 66 1
= 239 98
imp 240 80
imp 238 241
imp 242 80
imp 243 80
all 244
imp 245 80
imp 246 80
all 247
imp 248 80
imp 208 249
all 250
all 251
= 17 0
= 1 98
imp 253 254
= 204 98
imp 256 80
all 257
imp 258 80
* 98 1
+ 260 5
= 261 113
imp 262 80
all 263
imp 264 80
imp 265 80
imp 238 266
imp 267 80
imp 259 268
imp 269 80
imp 255 270
imp 271 80
imp 243 272
all 273
all 274
all 275
all 276
= 5 0
= 1 17
imp 278 279
= 204 17
imp 281 80
all 282
imp 283 80
+ 67 5
= 285 98
imp 286 80
all 287
imp 288 80
imp 289 80
imp 196 290
imp 291 80
imp 284 292
imp 293 80
imp 280 294
imp 295 80
imp 296 80
all 297
imp 298 80
all 299
all 300
s 113
+ 302 1
v n5
s 304
= 303 305
imp 306 80
all 307
imp 308 80
* 302 5
+ 310 98
= 311 304
* 302 1
+ 313 17
= 314 304
imp 315 181
imp 312 316
imp 309 317
all 318
all 319
all 320
all 321
all 322
all 323
+ 216 1
= 325 304
imp 326 80
all 327
imp 328 80
* 113 98
+ 330 17
= 331 304
imp 332 80
imp 329 333
imp 334 80
= 7 304
imp 336 80
all 337
imp 338 80
* 113 5
+ 340 1
= 341 304
imp 342 80
imp 339 343
imp 344 80
= 98 5
= 17 1
imp 347 80
imp 346 348
imp 349 80
imp 345 350
imp 335 351
all 352
all 353
all 354
all 355
all 356
all 357
imp 253 278
= 7 113
imp 360 80
all 361
imp 362 80
* 98 17
+ 364 1
= 365 113
imp 366 80
imp 363 367
imp 368 80
imp 369 80
all 370
imp 371 80
imp 259 372
imp 373 80
imp 359 374
imp 375 80
imp 272 243
imp 376 377
imp 259 378
all 379
all 380
all 381
all 382
imp 272 240
imp 376 384
all 385
all 386
all 387
all 388
imp 278 168
imp 284 246
imp 391 80
imp 390 392
imp 393 80
all 241
imp 395 80
imp 394 396
all 397
all 398
all 399
imp 196 80
hyp
spec 202 1 402
spec 201 5 403
= 325 98
imp 405 80
all 406
imp 407 80
spec 158 17 402
* 113 6
+ 410 1
= 411 98
imp 412 80
all 413
imp 414 80
= 325 410
imp 416 80
all 417
imp 418 80
* 304 145
= 303 420
imp 421 80
all 422
imp 423 80
+ 420 1
= 425 5
imp 426 80
all 427
imp 428 80
= 303 5
imp 430 80
all 431
imp 432 80
imp 429 433
imp 424 434
+ 305 1
= 436 17
imp 437 80
all 438
imp 439 80
= 436 5
imp 441 80
all 442
imp 443 80
imp 94 444
imp 440 445
all 446
* 98 170
spec 111 145 402
spec 447 448 449
spec 435 17 450
+ 304 113
+ 452 1
= 453 410
imp 454 80
all 455
imp 456 80
= 325 452
imp 458 80
all 459
imp 460 80
v n6
+ 462 304
= 303 463
imp 464 80
all 465
imp 466 80
+ 463 1
= 468 5
imp 469 80
all 470
imp 471 80
imp 472 433
imp 467 473
+ 113 98
spec 447 475 449
spec 474 448 476
= 145 475
= 216 1
imp 479 433
spec 96 145 402
spec 480 475 481
mp 478 482 402
mp 461 477 483
+ 340 113
+ 485 1
= 486 410
imp 487 80
all 488
imp 489 80
= 453 485
imp 491 80
all 492
imp 493 80
* 304 17
+ 495 304
= 468 496
imp 497 80
all 498
imp 499 80
+ 496 1
= 501 5
imp 502 80
all 503
imp 504 80
imp 505 472
imp 500 506
v n7
+ 508 462
+ 509 1
= 510 17
imp 511 80
all 512
imp 513 80
= 510 5
imp 515 80
all 516
imp 517 80
imp 94 518
imp 514 519
all 520
+ 260 98
spec 111 475 402
spec 521 522 523
spec 507 448 524
= 114 113
imp 526 80
all 527
imp 528 80
+ 304 1
= 530 340
imp 531 80
all 532
imp 533 80
+ 462 1
= 535 495
imp 536 80
all 537
imp 538 80
= 530 5
imp 540 80
all 541
imp 542 80
+ 495 5
= 468 544
imp 545 80
all 546
imp 547 80
imp 543 548
imp 539 549
+ 508 1
* 462 98
= 551 552
imp 553 80
all 554
imp 555 80
+ 508 17
+ 557 1
+ 552 5
= 558 559
imp 560 80
all 561
imp 562 80
imp 94 563
imp 556 564
all 565
v n8
+ 567 1
= 568 98
imp 569 80
all 570
imp 571 80
+ 567 17
+ 573 1
= 574 121
imp 575 80
all 576
imp 577 80
imp 94 578
imp 572 579
all 580
all 581
spec 130 113 402
spec 582 260 583
spec 566 98 584
spec 550 98 585
mp 534 586 402
spec 83 98 402
mp 529 587 588
mp 494 525 589
= 522 448
= 485 1
imp 592 505
spec 96 522 402
spec 593 448 594
* 1 98
+ 596 98
= 1 410
= 410 1
* 98 204
+ 51 5
* 113 601
= 602 1
+ 98 596
+ 1 113
= 114 605
spec 15 98 402
spec 606 596 607
* 98 51
+ 609 260
* 113 51
+ 611 340
= 612 1
+ 98 260
+ 113 340
= 615 114
* 113 1
* 1 113
= 617 618
spec 63 98 402
spec 619 1 620
refl 614
law 622
subst 616 260 596 621 623
+ 1 340
= 612 625
spec 53 98 402
refl 610
law 628
subst 626 609 98 627 629
subst 613 614 604 624 630
* 113 204
+ 611 617
= 632 633
* 304 8
* 304 5
* 304 1
+ 636 637
= 635 638
all 639
spec 71 98 402
spec 640 51 641
spec 634 1 642
subst 603 610 604 631 643
subst 603 604 597 608 644
= 410 617
= 6 1
+ 1 51
spec 15 1 402
spec 14 51 649
+ 5 51
= 1 651
= 651 1
+ 1 0
s 654
+ 5 0
s 656
= 657 170
add0 1
law 659
refl 655
law 661
subst 658 654 1 660 662
addS 1 0
law 664
subst 653 655 170 663 665
refl 648
law 667
subst 652 648 170 666 668
subst 647 648 204 650 669
refl 448
law 671
subst 646 170 204 670 672
subst 599 600 597 645 673
subst 598 448 597 674 672
= 485 605
refl 522
law 677
subst 676 260 596 621 678
subst 592 597 448 675 679
mp 591 595 680
mp 490 590 681
mp 457 484 682
mp 419 451 683
= 133 98
imp 685 80
all 686
imp 687 80
= 411 132
imp 689 80
all 690
imp 691 80
* 304 98
= 425 693
imp 694 80
all 695
imp 696 80
+ 693 1
= 698 5
imp 699 80
all 700
imp 701 80
imp 702 429
imp 697 703
* 462 216
+ 705 1
= 706 17
imp 707 80
all 708
imp 709 80
= 706 5
imp 711 80
all 712
imp 713 80
imp 94 714
imp 710 715
all 716
spec 111 448 402
spec 717 134 718
spec 704 17 719
= 530 304
imp 721 80
all 722
imp 723 80
= 425 636
imp 725 80
all 726
imp 727 80
imp 163 728
imp 724 729
= 535 462
imp 731 80
all 732
imp 733 80
* 462 17
+ 735 1
* 462 5
= 736 737
imp 738 80
all 739
imp 740 80
imp 94 741
imp 734 742
all 743
= 551 98
imp 745 80
all 746
imp 747 80
* 508 17
+ 749 1
= 750 134
imp 751 80
all 752
imp 753 80
imp 94 754
imp 748 755
all 756
all 757
spec 143 98 402
spec 758 98 759
spec 744 170 760
spec 730 5 761
mp 529 762 588
mp 196 763 402
mp 692 720 764
= 98 0
imp 766 278
= 204 113
imp 768 80
all 769
imp 770 80
imp 339 686
imp 772 80
imp 773 80
all 774
imp 775 80
imp 771 776
imp 777 80
imp 767 778
imp 779 80
= 113 0
imp 781 168
= 204 304
imp 783 80
all 784
imp 785 80
= 7 462
imp 787 80
all 788
imp 789 80
+ 636 1
= 791 113
imp 792 80
imp 790 793
imp 794 80
imp 795 80
all 796
imp 797 80
imp 786 798
imp 799 80
imp 782 800
imp 801 80
all 793
imp 803 80
imp 802 804
= 239 304
imp 806 80
imp 238 807
imp 808 80
imp 809 80
all 810
imp 811 80
imp 284 812
imp 813 80
imp 390 814
imp 815 80
all 807
imp 817 80
imp 816 818
all 819
spec 399 17 402
spec 820 98 821
spec 805 5 822
mp 780 823 402
mp 688 765 824
mp 415 684 825
mp 408 409 826
intro 827
mp 401 404 828
intro 829
intro 830
intro 831
intro 832
gen 833
gen 834
gen 835
gen 836
gen 837
intro 838
imp 272 80
all 840
= 1 113
imp 278 842
= 285 304
imp 844 80
all 845
imp 846 80
imp 847 80
imp 196 848
imp 849 80
imp 284 850
imp 851 80
imp 843 852
imp 853 80
imp 854 80
all 855
imp 856 80
spec 300 17 402
spec 857 5 858
all 367
imp 860 80
spec 367 1 402
imp 766 253
+ 330 1
= 864 304
imp 865 80
imp 339 866
imp 867 80
imp 868 80
all 869
imp 870 80
imp 771 871
imp 872 80
imp 863 873
imp 874 80
imp 766 842
+ 617 5
= 877 304
imp 878 80
all 879
imp 880 80
imp 881 80
imp 363 882
imp 883 80
imp 771 884
imp 885 80
imp 876 886
imp 887 80
imp 888 366
imp 875 889
imp 781 278
+ 495 1
= 892 462
imp 893 80
imp 790 894
imp 895 80
imp 896 80
all 897
imp 898 80
imp 786 899
imp 900 80
imp 891 901
imp 902 80
= 1 304
imp 781 904
+ 637 5
= 906 462
imp 907 80
all 908
imp 909 80
imp 910 80
imp 339 911
imp 912 80
imp 786 913
imp 914 80
imp 905 915
imp 916 80
imp 917 342
imp 903 918
all 919
= 365 508
imp 921 80
imp 363 922
imp 923 80
imp 924 80
all 925
imp 926 80
imp 259 927
imp 928 80
imp 359 929
imp 930 80
= 1 462
imp 253 932
= 261 508
imp 934 80
all 935
imp 936 80
imp 937 80
imp 238 938
imp 939 80
imp 259 940
imp 941 80
imp 933 942
imp 943 80
= 239 462
imp 944 945
imp 931 946
all 947
all 948
spec 388 98 402
spec 949 17 950
spec 920 5 951
spec 890 1 952
mp 376 953 402
mp 272 954 402
mp 240 862 955
intro 956
mp 861 402 957
intro 958
gen 959
mp 841 859 960
intro 961
dne 962
intro 963
gen 964
gen 965
gen 966
mp 400 839 967
intro 968
imp 253 80
imp 888 369
imp 875 971
imp 771 972
imp 917 345
imp 903 974
imp 786 975
all 976
imp 945 80
imp 238 978
imp 979 80
imp 944 980
imp 931 981
imp 259 982
all 983
all 984
spec 382 98 402
spec 985 17 986
spec 977 5 987
spec 973 1 988
= 0 17
imp 990 80
= 2 98
imp 992 80
all 993
imp 994 80
= 0 1
imp 996 80
imp 997 208
imp 88 998
spec 187 0 402
spec 999 17 1000
spec 88 17 402
mp 995 1001 1002
refl 0
law 1004
subst 168 0 17 402 1005
mp 253 402 1006
intro 1007
mp 991 1003 1008
mp 259 989 1009
mp 376 1010 402
mp 272 1011 402
mp 240 402 402
intro 1013
intro 1014
mp 242 1012 1015
intro 1016
dne 1017
mp 240 402 1018
intro 1019
+ 364 5
= 1021 1
mp 255 402 402
intro 1023
intro 1024
mp 271 402 1025
intro 1026
dne 1027
mp 253 1028 402
spec 3 1 402
= 1021 13
= 364 1
* 0 5
spec 49 5 402
* 1 17
= 364 1035
refl 66
law 1037
subst 1036 17 0 402 1038
subst 1032 1033 0 1034 1039
refl 239
law 1041
subst 1031 66 0 1040 1042
subst 1022 2 1 1030 1043
subst 1022 1 98 1029 1044
mp 240 402 1045
intro 1046
mp 970 1020 1047
intro 1048
dne 1049
intro 1050
intro 1051
gen 1052
gen 1053
gen 1054
gen 1055
mp 389 969 1056
intro 1057
mp 373 402 402
intro 1059
intro 1060
mp 375 402 1061
intro 1062
dne 1063
mp 259 1064 402
= 146 113
imp 1066 80
all 1067
imp 1068 80
= 1021 113
imp 1070 80
imp 1069 1071
imp 1072 80
+ 617 17
= 1074 304
imp 1075 80
all 1076
imp 1077 80
imp 1078 80
imp 1069 1079
imp 1080 80
imp 329 1076
imp 1082 80
* 304 113
+ 1084 1
= 1085 462
imp 1086 80
imp 790 1087
imp 1088 80
= 98 1
= 5 17
imp 1091 80
imp 1090 1092
= 146 304
imp 1094 80
all 1095
imp 1096 80
+ 330 5
= 1098 304
imp 1099 80
imp 1097 1100
imp 1101 80
= 325 462
imp 1103 80
all 1104
imp 1105 80
+ 1084 17
= 1107 462
imp 1108 80
imp 1106 1109
imp 1110 80
= 791 462
imp 1112 80
imp 790 1113
imp 1114 80
= 113 5
imp 1116 348
imp 1117 80
imp 1115 1118
imp 1111 1119
= 303 508
imp 1121 80
all 1122
imp 1123 80
* 462 304
+ 1125 98
= 1126 508
imp 1127 80
imp 1124 1128
imp 1129 80
= 7 508
imp 1131 80
all 1132
imp 1133 80
+ 737 1
= 1135 508
imp 1136 80
imp 1134 1137
imp 1138 80
= 304 5
imp 1090 80
imp 1140 1141
imp 1142 80
imp 1139 1143
imp 1130 1144
all 1145
= 325 567
imp 1147 80
all 1148
imp 1149 80
* 508 462
+ 1151 17
= 1152 567
imp 1153 80
imp 1150 1154
imp 1155 80
= 7 567
imp 1157 80
all 1158
imp 1159 80
* 508 5
+ 1161 1
= 1162 567
imp 1163 80
imp 1160 1164
imp 1165 80
= 462 5
imp 1167 348
imp 1168 80
imp 1166 1169
imp 1156 1170
all 1171
all 1172
v n9
= 325 1174
imp 1175 80
all 1176
imp 1177 80
* 567 98
+ 1179 17
= 1180 1174
imp 1181 80
imp 1178 1182
imp 1183 80
= 7 1174
imp 1185 80
all 1186
imp 1187 80
* 567 5
+ 1189 1
= 1190 1174
imp 1191 80
imp 1188 1192
imp 1193 80
imp 1194 350
imp 1184 1195
all 1196
all 1197
all 1198
v n10
= 331 1200
imp 1201 80
imp 329 1202
imp 1203 80
= 341 1200
imp 1205 80
imp 339 1206
imp 1207 80
imp 1208 350
imp 1204 1209
all 1210
all 1211
all 1212
all 1213
spec 357 304 402
spec 1214 113 1215
spec 1199 98 1216
spec 1173 5 1217
spec 1146 1 1218
spec 1120 17 1219
mp 1102 1220 402
mp 1083 1221 402
mp 1091 402 402
intro 1223
intro 1224
mp 1093 1222 1225
intro 1226
dne 1227
subst 1089 5 17 1228 402
intro 1229
mp 329 402 402
mp 1075 1231 402
intro 1232
mp 1083 1230 1233
mp 335 402 1234
intro 1235
gen 1236
mp 1077 402 1237
intro 1238
dne 1239
intro 1240
mp 1078 402 402
intro 1242
intro 1243
mp 1080 402 1244
intro 1245
dne 1246
mp 1078 1241 1247
intro 1248
mp 1069 402 402
intro 1250
intro 1251
mp 1080 402 1252
intro 1253
dne 1254
mp 1069 1249 1255
intro 1256
= 5 113
imp 766 1258
imp 771 1081
imp 1260 80
imp 1259 1261
mp 1260 402 402
intro 1263
intro 1264
mp 1262 402 1265
intro 1266
dne 1267
mp 771 1268 402
mp 1081 1257 1269
intro 1270
mp 366 402 402
intro 1272
intro 1273
mp 368 402 1274
intro 1275
dne 1276
mp 366 1271 1277
intro 1278
mp 363 402 402
intro 1280
intro 1281
mp 368 402 1282
intro 1283
dne 1284
mp 363 1279 1285
intro 1286
mp 369 1287 402
mp 1073 402 1288
intro 1289
gen 1290
mp 371 1065 1291
intro 1292
dne 1293
intro 1294
intro 1295
intro 1296
gen 1297
gen 1298
gen 1299
gen 1300
mp 383 1058 1301
intro 1302
= 304 170
imp 1304 80
all 1305
spec 209 113 402
= 204 216
imp 1308 80
all 1309
imp 1310 80
= 204 302
imp 1312 80
all 1313
imp 1314 80
imp 433 208
imp 1315 1316
imp 94 208
imp 284 1318
all 1319
spec 111 51 402
spec 1320 145 1321
spec 1317 113 1322
imp 88 214
spec 152 0 402
spec 1324 17 1325
mp 995 1326 1002
mp 1311 1323 1327
intro 1231
intro 1329
mp 334 402 1330
intro 1331
dne 1332
mp 329 1328 1333
mp 786 1307 1334
= 113 17
imp 346 80
imp 1336 1337
imp 1338 80
= 303 6
imp 1340 80
all 1341
imp 1342 80
* 170 113
+ 1344 98
= 1345 462
imp 1346 80
imp 1343 1347
imp 1348 80
* 170 17
+ 1350 5
= 1351 462
imp 1352 80
imp 150 1353
imp 1354 80
= 99 304
imp 1356 80
all 1357
imp 1358 80
= 530 98
imp 1360 80
all 1361
imp 1362 80
= 535 5
imp 1364 80
all 1365
imp 1366 80
= 8 462
imp 1368 80
all 1369
imp 1370 80
= 304 1
imp 1371 1372
imp 1367 1373
spec 191 113 402
spec 1374 17 1375
= 325 145
imp 1377 80
all 1378
imp 1379 80
* 6 98
+ 1381 17
= 1382 508
+ 55 113
= 1384 508
= 8 113
imp 1386 80
all 1387
imp 1388 80
imp 1385 1389
imp 1383 1390
imp 1380 1391
= 303 216
imp 1393 80
all 1394
imp 1395 80
* 145 5
+ 1397 98
= 1398 567
* 145 1
+ 1400 304
= 1401 567
imp 1402 181
imp 1399 1403
imp 1396 1404
all 1405
= 436 302
imp 1407 80
all 1408
imp 1409 80
* 216 5
+ 1411 113
= 1412 1174
+ 221 17
= 1414 1174
imp 1415 181
imp 1413 1416
imp 1410 1417
all 1418
all 1419
= 311 1200
= 314 1200
imp 1422 181
imp 1421 1423
imp 309 1424
all 1425
all 1426
all 1427
v n11
= 311 1429
= 314 1429
imp 1431 181
imp 1430 1432
imp 309 1433
all 1434
all 1435
all 1436
all 1437
spec 323 462 402
spec 1438 1 1439
spec 1428 5 1440
spec 1420 98 1441
spec 1406 17 1442
spec 1392 113 1443
mp 150 1444 402
mp 1352 1445 402
mp 1346 1446 402
mp 1363 1376 1447
= 436 145
imp 1449 80
all 1450
imp 1451 80
* 6 304
+ 1453 113
= 1454 508
+ 55 17
= 1456 508
imp 1457 1371
imp 1455 1458
imp 1452 1459
s 462
+ 1461 1
= 1462 216
imp 1463 80
all 1464
imp 1465 80
+ 1397 304
= 1467 567
+ 1400 98
= 1469 567
imp 1470 181
imp 1468 1471
imp 1466 1472
all 1473
s 508
+ 1475 1
= 1476 302
imp 1477 80
all 1478
imp 1479 80
+ 1411 462
= 1481 1174
imp 1482 1416
imp 1480 1483
all 1484
all 1485
spec 1428 98 1440
spec 1486 5 1487
spec 1474 113 1488
spec 1460 17 1489
mp 1343 1490 402
mp 1346 1491 402
mp 1352 1492 402
mp 1359 1448 1493
mp 1336 402 1494
+ 1344 5
= 1345 1496
= 605 42
imp 1498 1336
+ 1 304
= 1500 13
imp 1501 1140
all 1502
spec 46 98 402
spec 1503 5 1504
spec 1499 1344 1505
= 1454 1
= 508 1
= 1382 1456
refl 113
law 1510
subst 904 113 17 1494 1511
refl 1351
law 1513
subst 1509 17 113 1512 1514
= 1 1382
subst 1516 1351 462 402 1514
subst 1508 1351 1496 1515 1517
subst 1507 462 1496 1518 402
mp 1497 1506 1519
mp 346 1495 1520
intro 1521
intro 1522
mp 1352 402 402
intro 1524
intro 1525
mp 1354 402 1526
intro 1527
dne 1528
mp 1352 1523 1529
intro 1530
mp 150 402 402
intro 1532
intro 1533
mp 1354 402 1534
intro 1535
dne 1536
mp 150 1531 1537
intro 1538
= 325 5
imp 1540 80
all 1541
imp 1542 80
+ 596 17
= 1544 508
imp 1545 80
imp 1543 1546
imp 1547 80
subst 1548 304 170 402 402
mp 1355 1539 1549
intro 1550
mp 1346 402 402
intro 1552
intro 1553
mp 1348 402 1554
intro 1555
dne 1556
mp 1346 1551 1557
intro 1558
mp 1343 402 402
intro 1560
intro 1561
mp 1348 402 1562
intro 1563
dne 1564
mp 1343 1559 1565
intro 1566
* 1 304
+ 1568 113
= 1569 508
imp 1570 80
imp 444 1571
imp 1572 80
subst 1573 304 170 402 402
mp 1349 1567 1574
mp 1339 402 1575
intro 1576
gen 1577
mp 1306 1335 1578
intro 1579
dne 1580
intro 1581
intro 1582
gen 1583
gen 1584
gen 1585
gen 1586
gen 1587
gen 1588
mp 358 1303 1589
intro 1590
* 305 17
+ 1592 113
s 1593
+ 1594 1
= 1595 1593
imp 1596 80
all 1597
imp 1598 80
spec 158 311 402
* 305 5
+ 1601 98
+ 1602 1
= 1603 1593
imp 1604 80
all 1605
imp 1606 80
= 1595 1602
imp 1608 80
all 1609
imp 1610 80
* 1461 98
+ 1612 304
s 1613
+ 1614 1
* 1461 17
+ 1616 113
= 1615 1617
imp 1618 80
all 1619
imp 1620 80
+ 1617 1
= 1622 5
imp 1623 80
all 1624
imp 1625 80
= 1615 5
imp 1627 80
all 1628
imp 1629 80
imp 1626 1630
imp 1621 1631
* 1475 113
+ 1633 462
s 1634
+ 1635 1
= 1636 17
imp 1637 80
all 1638
imp 1639 80
= 1636 5
imp 1641 80
all 1642
imp 1643 80
imp 94 1644
imp 1640 1645
all 1646
s 311
spec 111 1648 402
spec 1647 314 1649
spec 1632 311 1650
+ 1592 305
+ 1652 1
= 1653 1602
imp 1654 80
all 1655
imp 1656 80
= 1595 1652
imp 1658 80
all 1659
imp 1660 80
+ 1612 1461
= 1615 1662
imp 1663 80
all 1664
imp 1665 80
+ 1662 1
= 1667 5
imp 1668 80
all 1669
imp 1670 80
imp 1671 1630
imp 1666 1672
+ 310 302
spec 1647 1674 1649
spec 1673 314 1675
+ 1592 302
+ 1677 1
= 1678 1652
imp 1679 80
all 1680
imp 1681 80
= 1595 1677
imp 1683 80
all 1684
imp 1685 80
+ 1612 305
= 1615 1687
imp 1688 80
all 1689
imp 1690 80
+ 1687 1
= 1692 5
imp 1693 80
all 1694
imp 1695 80
imp 1696 1630
imp 1691 1697
+ 310 216
spec 1647 1699 1649
spec 1698 1674 1700
= 1648 1699
= 1594 1
imp 1703 1630
spec 96 1648 402
spec 1704 1699 1705
= 1 1677
addS 310 98
law 1708
refl 1699
law 1710
subst 1707 1699 1648 1709 1711
mp 1702 1706 1712
mp 1686 1701 1713
+ 1592 1
= 1715 1592
imp 1716 80
all 1717
imp 1718 80
+ 1612 1
= 1720 1612
imp 1721 80
all 1722
imp 1723 80
+ 1612 5
= 1692 1725
imp 1726 80
all 1727
imp 1728 80
imp 444 1729
imp 1724 1730
+ 1633 1
= 1732 1633
imp 1733 80
all 1734
imp 1735 80
+ 1633 17
+ 1737 1
+ 1633 5
= 1738 1739
imp 1740 80
all 1741
imp 1742 80
imp 94 1743
imp 1736 1744
all 1745
s 567
* 1747 304
+ 1748 1
= 1749 98
imp 1750 80
all 1751
imp 1752 80
+ 1748 17
+ 1754 1
= 1755 121
imp 1756 80
all 1757
imp 1758 80
imp 94 1759
imp 1753 1760
all 1761
all 1762
spec 130 310 402
spec 1763 310 1764
spec 1746 216 1765
spec 1731 302 1766
spec 83 310 402
mp 1719 1767 1768
mp 309 1769 402
mp 1682 1714 1770
mp 1661 1676 1771
+ 1601 1
= 1773 1602
imp 1774 80
all 1775
imp 1776 80
= 1653 1601
imp 1778 80
all 1779
imp 1780 80
= 1667 1616
imp 1782 80
all 1783
imp 1784 80
+ 1616 1
= 1786 5
imp 1787 80
all 1788
imp 1789 80
imp 1790 1671
imp 1785 1791
+ 1633 1475
+ 1793 1
= 1794 17
imp 1795 80
all 1796
imp 1797 80
= 1794 5
imp 1799 80
all 1800
imp 1801 80
imp 94 1802
imp 1798 1803
all 1804
spec 111 1674 402
spec 1805 313 1806
spec 1792 314 1807
* 305 145
+ 1809 1
= 1810 1601
imp 1811 80
all 1812
imp 1813 80
= 1653 1809
imp 1815 80
all 1816
imp 1817 80
* 1461 216
= 1667 1819
imp 1820 80
all 1821
imp 1822 80
+ 1819 1
= 1824 5
imp 1825 80
all 1826
imp 1827 80
imp 1828 1671
imp 1823 1829
* 302 6
spec 1805 1831 1806
spec 1830 313 1832
= 1674 1831
= 1652 1
imp 1835 1671
spec 96 1674 402
spec 1836 1831 1837
= 1 1809
mulS 302 5
law 1840
refl 1831
law 1842
subst 1839 1831 1674 1841 1843
mp 1834 1838 1844
mp 1818 1833 1845
= 436 305
imp 1847 80
all 1848
imp 1849 80
= 1462 1461
imp 1851 80
all 1852
imp 1853 80
* 1461 5
= 1824 1855
imp 1856 80
all 1857
imp 1858 80
imp 1543 1859
imp 1854 1860
= 1476 1475
imp 1862 80
all 1863
imp 1864 80
* 1475 17
+ 1866 1
* 1475 5
= 1867 1868
imp 1869 80
all 1870
imp 1871 80
imp 94 1872
imp 1865 1873
all 1874
+ 1747 1
= 1876 98
imp 1877 80
all 1878
imp 1879 80
* 1747 17
+ 1881 1
= 1882 134
imp 1883 80
all 1884
imp 1885 80
imp 94 1886
imp 1880 1887
all 1888
all 1889
spec 143 302 402
spec 1890 302 1891
spec 1875 6 1892
spec 1861 1 1893
spec 83 302 402
mp 1850 1894 1895
mp 163 1896 402
mp 1814 1846 1897
mp 1781 1808 1898
= 314 314
spec 1775 17 402
refl 314
law 1902
mp 1900 1901 1903
intro 1904
mp 1777 1899 1905
mp 1657 1772 1906
mp 1611 1651 1907
= 314 311
= 1602 1
imp 1910 1626
spec 96 314 402
spec 1911 311 1912
= 1 1593
refl 311
law 1915
subst 1914 311 304 402 1916
subst 1910 304 311 1917 402
mp 1909 1913 1918
mp 1607 1908 1919
mp 1599 1600 1920
intro 1921
imp 181 80
spec 198 1 402
spec 197 5 1924
mp 1923 1925 402
mp 163 1922 1926
intro 1927
dne 1928
intro 1929
intro 1930
intro 1931
gen 1932
gen 1933
gen 1934
gen 1935
gen 1936
gen 1937
mp 324 1591 1938
intro 1939
= 239 113
imp 1941 80
imp 238 1942
imp 1943 80
imp 1944 80
all 1945
imp 1946 80
imp 1947 80
all 1948
imp 1949 80
imp 208 1950
spec 251 5 402
spec 1951 1 1952
spec 999 1 1000
spec 88 1 402
mp 88 1954 1955
subst 168 0 1 402 1005
mp 168 402 1957
intro 1958
mp 997 1956 1959
mp 208 1953 1960
imp 841 80
imp 888 80
all 1963
imp 1964 80
spec 1963 1 402
imp 369 888
imp 345 917
all 1968
imp 980 944
all 1970
all 1971
spec 276 98 402
spec 1972 17 1973
spec 1969 5 1974
spec 1967 1 1975
mp 243 1976 402
mp 272 1966 1977
intro 1978
mp 1965 402 1979
intro 1980
gen 1981
mp 245 402 1982
intro 1983
dne 1984
mp 1962 402 1985
intro 1986
gen 1987
mp 248 1961 1988
intro 1989
dne 1990
mp 299 402 1991
intro 1992
= 5 5
imp 168 1994
+ 56 17
= 1996 17
imp 1997 80
all 1998
imp 1999 80
imp 2000 80
imp 163 2001
imp 2002 80
imp 208 2003
imp 2004 80
imp 1995 2005
imp 2006 80
spec 297 5 402
refl 5
law 2009
intro 2010
mp 1995 402 2011
imp 208 997
spec 166 0 402
spec 2013 1 2014
mp 208 2015 402
= 1 5
refl 1
law 2018
subst 2017 1 0 402 2019
mp 996 2016 2020
intro 2021
dne 2022
intro 2023
mp 2004 2012 2024
intro 2025
mp 2007 2008 2026
intro 2027
mp 299 402 2028
intro 2029
mp 169 1993 2030
intro 2031
dne 2032
gen 2033
gen 2034
mp 301 1940 2035
intro 2036
spec 2013 17 2014
= 204 145
imp 2039 80
all 2040
imp 2041 80
imp 163 208
imp 2042 2043
spec 1320 170 1321
spec 2044 17 2045
spec 1324 1 1325
mp 88 2047 1955
mp 214 2046 2048
mp 238 402 402
intro 2050
intro 2051
mp 242 402 2052
intro 2053
dne 2054
mp 238 2049 2055
mp 259 2038 2056
refl 17
law 2058
subst 254 17 0 402 2059
mp 990 2057 2060
intro 2061
dne 2062
intro 2063
mp 255 402 2064
mp 238 402 2055
spec 263 5 402
mp 242 402 1015
intro 2068
dne 2069
mp 240 2067 2070
intro 2071
mp 265 2066 2072
intro 2073
intro 2074
mp 269 2065 2075
intro 2076
intro 2077
gen 2078
gen 2079
gen 2080
gen 2081
mp 277 2037 2082
intro 2083
spec 209 1 402
mp 208 2085 402
+ 134 1
= 2087 113
imp 2088 80
imp 363 2089
imp 2090 80
imp 2091 80
all 2092
imp 2093 80
imp 2094 80
all 2095
imp 2096 80
imp 812 80
all 2098
imp 2099 80
subst 279 5 170 402 2010
= 7 145
imp 2102 80
all 2103
imp 2104 80
+ 1400 5
= 2106 113
imp 2107 80
all 2108
imp 2109 80
imp 2110 80
imp 2105 2111
imp 2112 80
imp 2113 80
all 2114
spec 233 1 402
spec 232 17 2116
= 7 302
imp 2118 80
all 2119
imp 2120 80
+ 1411 1
= 2122 304
imp 2123 80
imp 2121 2124
imp 2125 80
imp 2126 80
all 2127
imp 2128 80
imp 2129 80
all 2130
imp 2131 80
= 7 305
imp 2133 80
all 2134
imp 2135 80
+ 310 1
= 2137 462
imp 2138 80
imp 2136 2139
imp 2140 80
imp 2141 80
all 2142
imp 2143 80
imp 2144 80
all 2145
imp 2146 80
spec 2145 1 402
= 146 216
imp 2149 80
all 2150
imp 2151 80
imp 2152 2108
imp 2153 80
spec 2127 5 402
mp 2152 402 402
mp 2107 2156 402
intro 2157
mp 2154 2155 2158
intro 2159
mp 2129 2148 2160
intro 2161
mp 2147 402 2162
intro 2163
gen 2164
mp 2109 402 2165
intro 2166
dne 2167
intro 2168
mp 2110 402 402
intro 2170
intro 2171
mp 2112 402 2172
intro 2173
dne 2174
mp 2110 2169 2175
intro 2176
mp 2105 402 402
intro 2178
intro 2179
mp 2112 402 2180
intro 2181
dne 2182
mp 2105 2177 2183
intro 2184
mp 2113 2185 402
mp 2132 402 2186
intro 2187
gen 2188
mp 2115 2117 2189
intro 2190
dne 2191
subst 2100 170 5 2101 2192
mp 2097 402 2193
intro 2194
gen 2195
mp 173 2086 2196
intro 2197
dne 2198
intro 2199
gen 2200
gen 2201
mp 252 2084 2202
intro 2203
= 222 145
imp 2205 80
all 2206
imp 2207 80
imp 2208 80
imp 220 2209
imp 2210 80
imp 2211 80
all 2212
imp 2213 80
imp 232 2214
all 2215
= 2106 0
imp 2217 80
all 2218
imp 2219 80
imp 2220 80
imp 2105 2221
imp 2222 80
imp 2223 80
all 2224
imp 2225 80
ind 232
+ 55 0
= 2228 0
imp 2229 80
all 2230
imp 2231 80
imp 2232 80
imp 214 2233
imp 2234 80
spec 2224 0 402
spec 214 1 402
mp 214 402 2237
* 170 0
+ 2239 0
= 2240 0
spec 2230 0 402
* 6 0
+ 2243 0
= 2244 1
mul0 170
law 2246
add0 2239
law 2248
subst 2245 2239 0 2247 2249
mp 2241 2242 2250
intro 2251
mp 2232 2238 2252
intro 2253
mp 2235 2236 2254
intro 2255
mp 2226 2227 2256
+ 313 5
= 2258 216
imp 2259 80
all 2260
imp 2261 80
imp 2262 80
imp 2121 2263
imp 2264 80
imp 2265 80
all 2266
imp 2267 80
mp 226 402 402
intro 2269
intro 2270
mp 228 402 2271
intro 2272
dne 2273
* 305 1
+ 2275 5
= 2276 302
imp 2277 80
all 2278
imp 2279 80
imp 2280 80
imp 2136 2281
imp 2282 80
imp 2283 80
all 2284
imp 2285 80
= 6 216
imp 2287 80
s 145
+ 2289 1
= 2290 302
imp 2291 80
all 2292
imp 2293 80
+ 313 145
= 2295 216
imp 2296 80
all 2297
imp 2298 80
imp 2299 80
imp 2294 2300
imp 2301 80
spec 2284 6 402
= 146 302
imp 2304 80
all 2305
imp 2306 80
= 145 1
imp 2308 80
s 216
+ 2310 1
= 2311 5
imp 2312 80
all 2313
imp 2314 80
imp 2309 2315
imp 1543 2316
spec 187 6 402
spec 2317 216 2318
mp 2307 2319 402
mp 2288 2320 402
mp 2294 402 2321
+ 221 6
= 2323 145
spec 2297 1 402
+ 310 145
= 2326 1
s 222
+ 310 17
s 2329
= 2330 170
refl 2328
law 2332
subst 2331 222 17 402 2333
addS 221 5
law 2335
subst 2327 2328 145 2334 2336
mp 2324 2325 2337
intro 2338
mp 2299 2322 2339
intro 2340
mp 2302 2303 2341
intro 2342
mp 2286 402 2343
intro 2344
+ 313 0
= 2346 216
imp 2347 80
all 2348
imp 2349 80
imp 2350 80
imp 1315 2351
imp 2352 80
spec 2284 0 402
spec 214 98 402
mp 1315 402 2355
* 216 170
+ 2357 0
= 2358 145
spec 2348 170 402
+ 1831 0
= 2361 1
+ 221 216
= 1674 1
+ 61 1
+ 61 145
= 2365 2366
= 1 302
= 1 145
refl 6
law 2370
subst 2369 6 216 402 2371
refl 216
law 2373
subst 2368 216 6 2372 2374
+ 55 6
refl 2376
law 2377
subst 2367 6 216 2375 2378
subst 2364 2323 145 2337 2379
mulS 216 1
law 2381
add0 2357
law 2383
subst 2362 2357 2363 2382 2384
subst 2362 2363 145 2380 2385
mp 2359 2360 2386
intro 2387
mp 2350 2356 2388
intro 2389
mp 2353 2354 2390
intro 2391
mp 2286 402 2392
intro 2393
mp 2288 2345 2394
intro 2395
dne 2396
mp 2286 402 2397
intro 2398
gen 2399
mp 225 2274 2400
intro 2401
dne 2402
intro 2403
mp 220 402 402
intro 2405
intro 2406
mp 228 402 2407
intro 2408
dne 2409
mp 220 2404 2410
mp 2268 402 2411
intro 2412
gen 2413
mp 231 402 2414
intro 2415
dne 2416
intro 2417
gen 2418
mp 2216 2257 2419
gen 2420
mp 234 2204 2421
intro 2422
gen 2048
mp 215 2423 2424
intro 2425
spec 175 1 402
mp 169 2427 2022
intro 2428
gen 2429
mp 210 2426 2430
intro 2431
mp 163 402 1926
intro 2433
dne 2434
intro 2435
gen 2436
gen 2437
mp 203 2432 2438
intro 2439
imp 2017 80
spec 187 1 402
spec 186 5 2442
imp 107 80
= 8 98
imp 2445 80
all 2446
imp 2447 80
imp 2444 2448
spec 183 5 402
spec 2449 1 2450
mp 177 2451 402
mp 181 2443 2452
imp 347 107
spec 96 5 402
spec 2454 1 2455
subst 2017 1 5 402 2019
mp 90 2456 2457
mp 94 402 2458
intro 2459
mp 2441 2453 2460
intro 2461
gen 2462
gen 2463
mp 199 2440 2464
intro 2465
= 146 17
imp 2467 80
all 2468
imp 2469 80
spec 158 5 402
= 325 17
imp 2472 80
all 2473
imp 2474 80
imp 94 1543
imp 2475 2476
= 303 17
imp 2478 80
all 2479
imp 2480 80
imp 94 433
imp 2481 2482
all 2483
spec 111 6 402
spec 2484 1 2485
spec 2477 5 2486
imp 348 1543
imp 107 2488
spec 187 5 402
spec 2489 1 2490
mp 94 2491 402
mp 164 2492 402
mp 163 2487 2493
mp 181 2494 402
mp 2470 2471 2495
intro 2496
dne 2497
intro 2498
intro 2499
gen 2500
gen 2501
mp 192 2466 2502
intro 2503
mp 169 2427 402
= 303 98
imp 2506 80
all 2507
imp 2508 80
spec 2507 1 402
+ 302 5
= 2511 1
= 1 119
refl 121
law 2514
subst 2513 121 17 402 2515
subst 254 17 121 2516 2059
= 2511 114
+ 1 98
+ 51 2519
+ 98 170
+ 113 6
= 1 2522
= 2522 1
+ 98 204
+ 113 601
= 2526 1
+ 51 99
+ 113 5
+ 51 2529
= 2530 204
spec 606 1 607
refl 2528
law 2533
subst 2531 99 2519 2532 2534
+ 113 204
+ 51 114
= 2536 2537
+ 304 8
+ 5 530
= 2539 2540
all 2541
spec 34 98 402
spec 2542 51 2543
spec 2538 1 2544
subst 2527 2528 2520 2535 2545
= 2522 114
refl 2521
law 2548
subst 2547 170 204 670 2549
subst 2524 2525 2520 2546 2550
subst 2523 2521 2520 2551 2549
+ 51 98
+ 2553 1
+ 51 113
+ 2555 5
= 2556 1
+ 2555 1
= 2558 2537
+ 601 1
+ 51 8
= 2560 2561
all 2562
spec 23 51 402
spec 2563 98 2564
spec 2559 1 2565
subst 2557 2528 2520 2535 2566
= 2511 13
= 302 1
+ 98 51
spec 606 51 607
+ 113 51
= 1 2572
= 2572 1
+ 98 0
s 2575
+ 113 0
s 2577
= 2578 170
add0 98
law 2580
refl 2576
law 2582
subst 2579 2575 98 2581 2583
addS 98 0
law 2585
subst 2574 2576 216 2584 2586
refl 2570
law 2588
subst 2573 2570 216 2587 2589
subst 2569 2570 2553 2571 2590
refl 325
law 2592
subst 2568 216 2553 2591 2593
subst 2512 2554 2520 2567 2594
subst 2512 2520 2521 2552 2595
subst 2518 170 5 2101 2596
subst 2512 121 17 2517 2597
mp 2472 2510 2598
intro 2599
mp 2509 402 2600
intro 2601
gen 2602
mp 173 2505 2603
intro 2604
dne 2605
mp 2475 402 2606
intro 2607
= 98 99
= 1 2575
+ 17 0
add0 17
law 2612
refl 2611
law 2614
subst 2610 2611 17 2613 2615
subst 2609 0 1 2020 2616
subst 1090 25 5 402 2617
mp 37 402 2618
intro 2619
dne 2620
mp 2475 402 2621
intro 2622
mp 169 2608 2623
intro 2624
dne 2625
mp 2475 402 2626
intro 2627
gen 2628
mp 93 402 2629
intro 2630
dne 2631
intro 2632
intro 2633
gen 2634
gen 2635
mp 188 2504 2636
intro 2637
= 8 145
imp 2639 80
all 2640
imp 2641 80
imp 200 2642
all 2643
imp 183 2644
all 2645
imp 88 80
= 8 0
imp 2648 80
all 2649
imp 2650 80
imp 2647 2651
all 2652
ind 183
mp 88 402 1955
intro 2655
dne 2656
intro 2657
gen 2658
mp 2653 2654 2659
= 25 216
imp 2661 80
all 2662
imp 2663 80
= 8 302
imp 2665 80
all 2666
imp 2667 80
spec 152 1 402
spec 151 17 2669
= 114 5
imp 2671 80
all 2672
imp 2673 80
imp 2674 80
imp 2675 1389
spec 2676 1 402
imp 2674 1343
spec 152 17 402
spec 2678 1 2679
mp 107 2680 402
subst 433 170 5 2101 2681
mp 2475 402 2682
intro 2683
mp 2444 2677 2684
mp 2448 2670 2685
subst 2668 170 5 2101 2686
mp 2664 402 2687
intro 2688
gen 2689
mp 173 2505 2690
intro 2691
dne 2692
mp 2642 402 2693
intro 2694
= 8 216
imp 2696 80
all 2697
imp 2698 80
spec 88 6 402
subst 2699 0 1 2020 2700
mp 2642 402 2701
intro 2702
mp 169 2695 2703
intro 2704
dne 2705
intro 2706
gen 2707
intro 2708
gen 2709
mp 2646 2660 2710
mp 184 2638 2711
intro 2712
= 170 0
imp 2714 80
= 6 170
imp 2716 80
all 2717
imp 2718 80
imp 2715 2719
imp 175 2720
all 2721
= 0 0
imp 2723 80
= 0 170
imp 2725 80
all 2726
imp 2727 80
imp 2724 2728
ind 175
mp 2723 402 1005
intro 2731
dne 2732
intro 2733
mp 2729 2730 2734
= 170 170
spec 2717 1 402
refl 170
law 2738
mp 2736 2737 2739
intro 2740
intro 2741
intro 2742
gen 2743
mp 2722 2735 2744
mp 176 2713 2745
intro 2746
mp 163 2487 402
spec 96 1 402
spec 95 5 2749
subst 279 5 1 402 2010
mp 2017 2750 2751
mp 181 2748 2752
mp 2470 2471 2753
intro 2754
intro 2755
gen 2756
gen 2757
mp 167 2747 2758
intro 2759
nz 1
law 2761
+ 5 170
= 2763 656
+ 1 6
= 2765 654
= 6 0
imp 2766 2767
+ 1 145
= 2769 13
= 145 5
imp 2770 2771
all 2772
spec 46 170 402
spec 2773 0 2774
spec 2768 5 2775
+ 17 6
= 2777 1
+ 145 5
= 2779 1
= 1 2611
add0 5
law 2782
refl 656
law 2784
subst 2781 656 5 2783 2785
subst 2780 5 656 2786 402
+ 51 13
= 1 2779
+ 51 17
+ 2790 5
= 2791 1
+ 51 18
= 2793 204
= 25 42
spec 15 5 402
spec 2795 1 2796
refl 2561
law 2798
subst 2794 8 13 2797 2799
+ 2790 1
+ 51 25
= 2801 2802
spec 2563 5 2564
spec 2803 1 2804
subst 2792 2561 2788 2800 2805
= 2779 13
spec 2795 51 2796
+ 17 51
= 1 2809
= 2809 1
s 2611
= 2812 170
refl 657
law 2814
subst 2813 656 5 2783 2815
addS 5 0
law 2817
subst 2811 657 6 2816 2818
refl 651
law 2820
subst 2810 651 6 2819 2821
subst 2308 651 601 2808 2822
refl 7
law 2824
subst 2807 6 601 2823 2825
subst 2780 2560 2788 2806 2826
subst 2789 7 2788 2827 2825
+ 5 204
+ 17 601
= 2830 1
+ 17 204
= 2832 2802
+ 98 8
+ 5 99
= 2834 2835
all 2836
spec 34 5 402
spec 2837 51 2838
spec 2833 1 2839
subst 2831 2561 2788 2800 2840
= 2777 25
refl 2763
law 2843
subst 2842 170 204 670 2844
subst 2778 2829 2788 2841 2845
subst 2778 2788 7 2828 2846
subst 2778 7 656 2787 2847
mp 2764 2776 2848
mp 2714 2762 2849
mp 80 402 2850
intro 2851
gen 2852
mp 156 402 2853
intro 2854
dne 2855
intro 2856
gen 2857
mp 159 2760 2858
intro 2859
spec 1378 1 402
+ 216 5
= 2862 170
= 1 121
refl 25
law 2865
subst 2864 25 5 402 2866
subst 279 5 25 2867 2010
= 2862 1
+ 51 42
s 25
s 121
= 1 2872
= 2872 1
+ 42 51
+ 5 98
+ 2876 51
= 2877 1
+ 1 2790
= 2829 2561
spec 34 1 402
spec 33 51 2881
spec 2880 17 2882
+ 1 2809
+ 5 2570
= 2885 8
= 99 2519
spec 15 17 402
spec 2887 51 2888
refl 2884
law 2890
subst 2886 2809 2790 2889 2891
+ 2876 1
= 2893 2835
spec 23 1 402
spec 22 17 2895
spec 2894 51 2896
subst 2878 2884 2879 2892 2897
subst 2878 2879 2870 2883 2898
s 42
= 1 2877
+ 42 0
s 2902
+ 2876 0
s 2904
= 2905 170
add0 42
law 2907
refl 2903
law 2909
subst 2906 2902 42 2908 2910
addS 42 0
law 2912
subst 2878 2903 2900 2911 2913
refl 2875
law 2915
subst 2901 2875 2900 2914 2916
= 2872 170
spec 2887 1 2888
refl 2871
law 2920
subst 2918 25 42 2919 2921
subst 2874 2900 2875 2917 2922
subst 2874 2875 2870 2899 2923
subst 2873 2871 2870 2924 2921
+ 2553 5
= 2926 1
+ 51 121
= 2928 204
refl 2802
law 2930
subst 2929 25 42 2919 2931
= 2554 2528
spec 2563 17 2564
spec 2933 1 2934
subst 2927 2802 2870 2932 2935
= 2862 13
= 1 2570
= 2570 1
= 2576 170
refl 2812
law 2941
subst 2940 2611 17 2613 2942
addS 17 0
law 2944
subst 2939 2812 145 2943 2945
refl 2809
law 2947
subst 2938 2809 145 2946 2948
subst 479 2809 2790 2889 2949
refl 146
law 2951
subst 2937 145 2790 2950 2952
subst 2869 2801 2870 2936 2953
subst 2869 2870 2871 2925 2954
subst 2863 25 5 2868 2955
mp 147 2861 2956
intro 2957
mp 1380 402 2958
intro 2959
gen 2960
mp 93 402 2961
intro 2962
dne 2963
intro 2964
gen 2965
gen 2966
mp 153 2860 2967
intro 2968
= 698 132
imp 2970 80
all 2971
imp 2972 80
* 462 113
+ 2974 1
= 2975 693
imp 2976 80
all 2977
imp 2978 80
* 5 98
+ 2980 617
+ 693 2981
= 2982 132
spec 2977 2981 402
* 17 113
+ 2985 61
+ 2974 2986
= 2987 596
+ 304 5
+ 462 17
= 1 2990
refl 2989
law 2992
subst 2991 2989 113 402 2993
subst 904 113 2989 2994 1511
* 2990 5
+ 2985 2996
+ 2974 2997
* 2990 1
= 2998 2999
= 1 2529
refl 99
law 3002
subst 3001 99 17 402 3003
subst 254 17 99 3004 2059
= 2998 1
* 98 304
+ 2980 3007
+ 1568 3008
+ 61 3009
* 2989 99
* 2990 2529
= 1 3012
= 3012 1
+ 5 304
* 3015 2519
+ 17 462
+ 5 113
* 3017 3018
= 3019 1
+ 61 2980
+ 1568 3007
+ 3021 3022
* 5 17
+ 3024 2985
* 5 462
* 113 462
+ 3026 3027
+ 3025 3028
= 3029 1
+ 2980 3022
+ 61 3031
+ 2985 3028
+ 3024 3033
+ 3024 1
= 3034 3035
+ 3026 1
+ 2985 3037
+ 2985 1
+ 3026 3039
= 3038 3040
+ 3007 8
+ 3007 1
+ 5 3043
= 3042 3044
all 3045
spec 34 2980 402
spec 3046 1568 3047
spec 3041 3007 3048
refl 3032
law 3050
subst 3036 3031 3009 3049 3051
+ 3025 1
+ 3024 3039
= 3053 3054
* 17 98
+ 3056 5
+ 3057 1
+ 3056 8
= 3058 3059
all 3060
spec 23 61 402
spec 3061 2980 3062
spec 3055 3022 3063
subst 3030 3032 3010 3052 3064
* 5 2519
* 304 2519
+ 3066 3067
* 17 3018
* 462 3018
+ 3069 3070
= 3071 1
+ 3021 3067
+ 3025 3070
= 3074 3053
= 3070 1
+ 637 693
+ 737 2974
= 3078 1
+ 1568 693
+ 3026 2974
= 3081 3037
* 462 1
* 1 462
= 3083 3084
spec 63 304 402
spec 3085 98 3086
refl 3080
law 3088
subst 3082 693 3007 3087 3089
+ 1 2974
= 3078 3091
spec 3085 1 3086
refl 3077
law 3094
subst 3092 637 1568 3093 3095
subst 3079 3080 3022 3090 3096
* 462 8
+ 737 3083
= 3098 3099
* 508 8
* 508 1
+ 1161 3102
= 3101 3103
all 3104
spec 71 304 402
spec 3105 1 3106
spec 3100 98 3107
subst 3076 3077 3022 3097 3108
refl 3073
law 3110
subst 3075 3067 3022 3109 3111
+ 1 3070
= 3071 3113
= 3069 1
+ 56 2980
+ 66 2985
+ 1 2985
= 3117 3118
= 67 1035
spec 63 5 402
spec 3120 1 3121
refl 3116
law 3123
subst 3119 56 61 3122 3124
* 98 8
+ 134 260
= 3126 3127
all 3128
spec 71 5 402
spec 3129 1 3130
spec 69 98 3131
subst 3115 3116 3021 3125 3132
refl 3068
law 3134
subst 3114 3066 3021 3133 3135
subst 3072 3073 3023 3112 3136
* 3017 1
+ 67 3083
= 3138 3139
* 121 1
+ 260 56
= 3141 3142
all 3143
spec 77 5 402
spec 3144 304 3145
spec 3140 2519 3146
subst 3020 3068 3023 3137 3147
subst 3020 3023 3010 3065 3148
* 3015 99
* 3017 2529
= 3151 3138
refl 3150
law 3153
subst 3152 99 2519 2532 3154
* 1 2529
= 3012 3156
+ 1 462
= 535 3158
spec 15 304 402
spec 3159 5 3160
refl 3011
law 3162
subst 3157 2989 3015 3161 3163
subst 3014 3150 3016 3155 3164
subst 3014 3016 3010 3149 3165
subst 3013 3011 3010 3166 3163
+ 1568 2980
+ 61 3168
+ 3007 3169
+ 3026 2985
+ 3024 3171
+ 3027 3172
= 3173 1
+ 3007 3168
+ 61 3175
+ 3027 3171
+ 3024 3177
= 3178 3035
= 3177 1
+ 3007 2980
+ 1568 3181
+ 3027 2985
+ 3026 3183
= 3184 3037
+ 3027 1
+ 1 3027
= 3186 3187
spec 15 3007 402
spec 3188 2980 3189
refl 3182
law 3191
subst 3185 3181 3008 3190 3192
+ 3027 3037
+ 3026 3186
= 3194 3195
* 304 508
+ 3197 8
+ 3197 1
+ 5 3199
= 3198 3200
all 3201
spec 34 3007 402
spec 3202 1568 3203
spec 3196 2980 3204
subst 3180 3182 3009 3193 3205
refl 3176
law 3207
subst 3179 3175 3009 3206 3208
+ 3027 3035
+ 3024 3186
= 3210 3211
spec 3202 61 3203
spec 3212 3168 3213
subst 3174 3176 3010 3209 3214
* 2989 1
+ 2980 3216
+ 3007 3217
+ 3027 2997
= 3219 3186
= 2997 1
+ 61 1568
+ 2980 3222
+ 3024 3026
+ 2985 3224
= 3225 1
+ 2980 1568
+ 61 3227
+ 2985 3026
+ 3024 3229
= 3230 3035
= 3039 3118
spec 15 2980 402
spec 3232 1568 3233
refl 3228
law 3235
subst 3231 3227 3168 3234 3236
+ 2985 3035
= 3238 3054
spec 3046 61 3047
spec 3239 1568 3240
subst 3226 3228 3169 3237 3241
= 2997 3039
= 2996 1
* 3015 1
* 3017 5
= 3246 1
+ 56 637
+ 66 737
= 3249 1
+ 61 637
+ 3024 737
= 3252 3035
refl 3251
law 3254
subst 3253 637 1568 3093 3255
+ 1 737
= 3249 3257
refl 3248
law 3259
subst 3258 56 61 3122 3260
subst 3250 3251 3222 3256 3261
spec 3140 1 3146
subst 3247 3248 3222 3262 3263
= 2996 61
refl 3216
law 3266
subst 3265 2989 3015 3161 3267
subst 3244 3245 3222 3264 3268
refl 3217
law 3270
subst 3243 3216 3222 3269 3271
subst 3221 3223 3169 3242 3272
refl 3218
law 3274
subst 3220 3217 3169 3273 3275
+ 1 2997
= 2998 3277
+ 693 3217
refl 3279
law 3280
subst 3278 693 3007 3087 3281
subst 3006 3218 3170 3276 3282
subst 3006 3170 3010 3215 3283
subst 3006 3010 3011 3167 3284
subst 3000 99 17 3005 3285
subst 2988 2989 113 2995 3286
mp 2983 2984 3287
intro 3288
mp 2979 402 3289
intro 3290
gen 3291
mp 102 402 3292
intro 3293
dne 3294
mp 2973 402 3295
intro 3296
gen 3297
mp 117 402 3298
intro 3299
dne 3300
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
mp 144 2969 3307
intro 3308
+ 304 98
+ 3310 1
= 3311 119
imp 3312 80
all 3313
imp 3314 80
+ 462 113
+ 3316 1
= 3317 3310
imp 3318 80
all 3319
imp 3320 80
+ 3310 8
= 3322 119
spec 3319 8 402
+ 3316 18
= 3325 2519
+ 2990 1
= 3325 3327
= 3325 1
+ 98 304
+ 5 3330
+ 1 3331
+ 2989 99
+ 2990 2529
= 1 3334
= 3334 1
+ 3015 2519
+ 3017 3018
= 3338 1
+ 1 3330
+ 5 3340
spec 2837 1 2838
spec 32 3330 3342
+ 304 2519
+ 5 3344
+ 462 3018
+ 17 3346
= 3347 25
= 3346 1
+ 1 3310
+ 5 3316
= 3351 8
spec 3159 98 3160
refl 3350
law 3354
subst 3352 3310 3330 3353 3355
+ 462 8
+ 5 535
= 3357 3358
+ 508 8
+ 5 551
= 3360 3361
all 3362
spec 34 304 402
spec 3363 1 3364
spec 3359 98 3365
subst 3349 3350 3340 3356 3366
refl 3345
law 3368
subst 3348 3344 3340 3367 3369
+ 3017 1
+ 17 535
= 3371 3372
+ 121 1
= 3374 2834
all 3375
spec 23 5 402
spec 3376 304 3377
spec 3373 2519 3378
subst 3339 3345 3341 3370 3379
subst 3339 3341 3332 3343 3380
+ 3015 99
+ 3017 2529
= 3383 3371
refl 3382
law 3385
subst 3384 99 2519 2532 3386
+ 1 2529
= 3334 3388
refl 3333
law 3390
subst 3389 2989 3015 3161 3391
subst 3336 3382 3337 3387 3392
subst 3336 3337 3332 3381 3393
subst 3335 3333 3332 3394 3391
+ 3330 13
+ 113 462
+ 5 17
+ 3397 3398
= 3399 1
+ 1 3015
+ 98 3401
+ 5 3017
+ 113 3403
= 3404 1
+ 98 3015
+ 1 3406
+ 113 3017
+ 5 3408
= 3409 8
+ 113 25
+ 17 114
= 3411 3412
spec 2542 5 2543
spec 3413 304 3414
refl 3407
law 3416
subst 3410 3406 3331 3415 3417
+ 113 8
+ 5 114
= 3419 3420
spec 2542 1 2543
spec 3421 3015 3422
subst 3405 3407 3332 3418 3423
+ 304 13
+ 98 3425
+ 462 3398
+ 113 3427
= 3428 114
= 3427 1
+ 1 2989
+ 5 2990
= 3432 8
refl 3431
law 3434
subst 3433 2989 3015 3161 3435
spec 3359 5 3365
subst 3430 3431 3401 3436 3437
refl 3426
law 3439
subst 3429 3425 3401 3438 3440
+ 3397 1
+ 113 535
= 3442 3443
+ 2989 1
= 3445 2539
all 3446
spec 23 98 402
spec 3447 304 3448
spec 3444 13 3449
subst 3400 3426 3402 3441 3450
subst 3400 3402 3332 3424 3451
+ 3330 8
+ 3397 18
= 3454 3442
refl 3453
law 3456
subst 3455 8 13 2797 3457
+ 1 18
= 3325 3459
refl 3322
law 3461
subst 3460 3310 3330 3353 3462
subst 3329 3453 3396 3458 3463
subst 3329 3396 3332 3452 3464
subst 3329 3332 3333 3395 3465
subst 3328 99 17 3005 3466
subst 3326 2989 113 2995 3467
mp 3323 3324 3468
intro 3469
mp 3321 402 3470
intro 3471
gen 3472
mp 102 402 3473
intro 3474
dne 3475
mp 3315 402 3476
intro 3477
gen 3478
mp 117 402 3479
intro 3480
dne 3481
intro 3482
intro 3483
gen 3484
gen 3485
gen 3486
gen 3487
mp 131 3309 3488
intro 3489
= 114 17
imp 3491 80
all 3492
imp 3493 80
= 3419 17
spec 1361 8 402
+ 304 18
= 3497 1
= 3497 13
+ 304 17
= 1 3500
refl 2529
law 3502
subst 3501 2529 98 402 3503
refl 98
law 3505
subst 842 98 2529 3504 3506
+ 1 3018
+ 2529 1
+ 3500 5
= 1 3510
= 3510 1
+ 3018 1
+ 17 304
+ 3514 5
= 3515 1
+ 5 605
spec 32 113 3342
+ 17 2989
= 3519 25
= 530 1500
spec 15 113 402
spec 3521 1 3522
refl 3420
law 3524
subst 3520 114 605 3523 3525
+ 3514 1
+ 17 530
= 3527 3528
spec 3376 113 3377
spec 3529 1 3530
subst 3516 3420 3517 3526 3531
subst 3516 3517 3508 3518 3532
= 3510 13
spec 3521 5 3522
refl 3509
law 3536
subst 3534 2529 3018 3535 3537
subst 3512 3513 3508 3533 3538
subst 3511 3509 3508 3539 3537
+ 113 13
+ 304 3398
= 3542 1
+ 5 3500
= 3544 8
refl 3388
law 3546
subst 3545 2529 3018 3535 3547
all 3359
spec 34 113 402
spec 3549 1 3550
spec 2541 5 3551
subst 3543 3388 3508 3548 3552
= 3497 530
refl 3419
law 3555
subst 3554 8 13 2797 3556
subst 3498 3541 3508 3553 3557
subst 3498 3508 3509 3540 3558
subst 3499 2529 98 3507 3559
subst 3498 99 17 3005 3560
mp 3495 3496 3561
intro 3562
mp 1363 402 3563
intro 3564
gen 3565
mp 102 402 3566
intro 3567
dne 3568
mp 3494 402 3569
intro 3570
gen 3571
mp 102 402 3572
intro 3573
dne 3574
intro 3575
intro 3576
gen 3577
gen 3578
gen 3579
mp 112 3490 3580
intro 3581
= 656 1
spec 92 0 402
= 2611 1
subst 3585 5 1 402 2783
mp 3583 3584 3586
intro 3587
intro 3588
gen 3589
gen 3590
mp 97 3582 3591
intro 3592
spec 86 1 402
mp 3 3594 1030
intro 3595
gen 3596
mp 89 3593 3597
intro 3598
= 654 1
spec 81 0 402
mp 3600 3601 660
intro 3602
gen 3603
mp 84 3599 3604
intro 3605
+ 98 17
* 3607 5
= 3608 1
* 1 18
* 5 3607
= 3611 1
+ 1035 61
+ 2980 3024
= 3614 1
+ 67 61
+ 134 3024
= 3617 2087
spec 63 1 402
spec 62 5 3619
refl 3616
law 3621
subst 3618 61 56 3620 3622
+ 1 3024
= 3614 3624
spec 62 17 3619
refl 3613
law 3627
subst 3625 1035 67 3626 3628
subst 3615 3616 74 3623 3629
* 5 99
+ 2980 56
= 3631 3632
spec 71 1 402
spec 70 17 3634
spec 3633 5 3635
subst 3612 3613 74 3630 3636
* 3607 1
* 1 3607
= 3638 3639
spec 63 18 402
spec 3640 1 3641
subst 3609 3610 74 3637 3642
gen 3643
gen 3644
gen 3645
mp 78 3606 3646
intro 3647
* 17 2763
* 17 170
+ 66 3650
= 3649 3651
imp 69 3652
all 3653
* 5 654
* 5 0
+ 56 3656
= 3655 3657
ind 69
* 17 656
= 3660 1
= 66 1
+ 56 0
+ 66 0
= 3664 239
* 17 0
= 1 3666
mul0 5
law 3668
refl 3656
law 3670
subst 3667 3656 0 3669 3671
refl 3663
law 3673
subst 3665 0 3656 3672 3674
= 1 3664
add0 56
law 3677
subst 3676 3663 56 3678 3674
subst 3662 3663 3657 3675 3679
= 3660 67
refl 3655
law 3682
subst 3681 654 1 660 3683
subst 3661 56 3657 3680 3684
mp 3658 3659 3685
* 98 2777
= 3687 1
* 17 9
s 18
* 98 3690
= 3691 1
+ 65 17
* 98 18
+ 3694 98
= 3695 1
+ 68 17
+ 364 134
+ 3698 98
= 3699 1
+ 67 17
+ 66 3701
+ 134 98
+ 364 3703
= 3704 365
* 98 6
= 1 3706
mulS 17 1
law 3708
refl 3650
law 3710
subst 3707 3650 3701 3709 3711
refl 3702
law 3713
subst 3705 3701 3650 3712 3714
+ 3698 1
+ 364 2087
= 3716 3717
+ 1098 1
+ 330 8
= 3719 3720
all 3721
spec 23 66 402
spec 3722 67 3723
spec 3718 17 3724
subst 3700 3702 3651 3715 3725
= 3695 2519
refl 3693
law 3728
subst 3727 65 68 402 3729
subst 3696 3697 3651 3726 3730
mulS 17 8
law 3732
subst 3692 3693 3651 3731 3733
= 3687 260
addS 5 1
law 3736
refl 3649
law 3738
subst 3735 2763 9 3737 3739
subst 3688 3689 3651 3734 3740
intro 3741
gen 3742
mp 3654 3686 3743
gen 3744
gen 3745
mp 72 3648 3746
intro 3747
* 5 170
* 170 5
= 3749 3750
imp 62 3751
all 3752
* 1 0
= 3754 48
ind 62
= 3656 1
= 1 1033
spec 49 1 402
refl 48
law 3760
subst 3758 48 0 3759 3761
mul0 1
law 3763
subst 3757 0 48 3762 3764
mp 3755 3756 3765
* 17 6
= 3767 1
+ 56 5
+ 66 17
= 3770 1
+ 61 5
* 6 17
= 1 3773
spec 59 1 402
spec 58 5 3775
refl 3750
law 3777
subst 3774 3750 3772 3776 3778
= 3770 42
refl 3769
law 3781
subst 3780 56 61 402 3782
subst 3771 3772 3750 3779 3783
mulS 5 1
law 3785
subst 3768 3769 3750 3784 3786
intro 3787
gen 3788
mp 3753 3766 3789
gen 3790
mp 64 3748 3791
intro 3792
* 6 170
+ 3749 170
= 3794 3795
imp 58 3796
all 3797
+ 3754 0
= 2239 3799
ind 58
= 2243 1
+ 3656 0
= 1 3803
add0 3754
law 3805
refl 3799
law 3807
subst 3804 3799 3754 3806 3808
= 1 3656
refl 3754
law 3811
subst 3810 3754 0 3764 3812
subst 996 3754 3799 3809 3813
subst 3802 0 3799 3814 2247
mp 3800 3801 3815
* 145 6
= 3817 1
+ 1397 145
= 3819 1
+ 57 6
+ 66 5
+ 3822 145
= 3823 1
+ 57 5
s 3825
+ 3822 17
s 3827
= 3828 1
+ 3769 1
s 3830
+ 3770 5
s 3832
= 3833 1
+ 3769 170
+ 3770 6
= 3836 2765
= 1 3767
refl 3749
law 3839
subst 3838 3749 3769 3786 3840
refl 3835
law 3842
subst 3837 3769 3749 3841 3843
= 1 3836
addS 3769 1
law 3846
subst 3845 3835 3831 3847 3843
subst 3834 3835 3795 3844 3848
= 3828 170
+ 3822 1
+ 239 5
= 3851 3852
+ 1021 1
+ 365 5
= 3854 3855
all 3856
spec 29 56 402
spec 3857 1 3858
spec 3853 5 3859
refl 3826
law 3861
subst 3850 3825 3830 3860 3862
subst 3829 3831 3795 3849 3863
addS 57 5
law 3865
subst 3824 3826 3795 3864 3866
= 3819 2769
subst 3868 55 57 402 2378
subst 3820 3821 3795 3867 3869
mulS 6 1
law 3871
subst 3818 2376 3795 3870 3872
intro 3873
gen 3874
mp 3798 3816 3875
gen 3876
mp 60 3793 3877
intro 3878
* 5 51
= 3880 1
+ 3754 1
+ 3656 5
= 3883 1
= 3883 13
refl 3882
law 3886
subst 3885 3754 0 3764 3887
subst 3884 2 1 1030 3888
mulS 1 0
law 3890
subst 3881 3882 1 3889 3891
gen 3892
mp 54 3879 3893
intro 3894
* 0 170
= 3896 0
imp 49 3897
all 3898
* 0 0
= 3900 0
ind 49
mul0 0
law 3903
mp 3901 3902 3904
* 0 6
= 3906 1
+ 48 0
+ 1033 0
= 3909 1
add0 48
law 3911
subst 3910 48 0 402 3912
mulS 0 1
law 3914
subst 3907 3908 0 3913 3915
intro 3916
gen 3917
mp 3899 3905 3918
mp 50 3895 3919
intro 3920
= 99 25
= 98 17
imp 3922 3923
= 114 8
imp 3925 1116
all 3926
spec 40 17 402
spec 3927 5 3928
spec 3924 1 3929
= 121 1
= 2876 1
spec 14 5 649
subst 3932 13 8 3933 402
subst 3931 42 8 3934 2919
mp 36 3930 3935
intro 3936
gen 3937
gen 3938
gen 3939
mp 47 3921 3940
intro 3941
+ 17 170
= 3943 2763
imp 3944 37
imp 38 3945
all 3946
= 656 654
imp 3948 90
ind 38
subst 3585 654 1 660 402
subst 347 656 1 3951 2786
intro 3952
mp 3949 3950 3953
= 2871 9
inj 25 8
law 3956
+ 98 6
= 3958 1
subst 3959 2763 9 3737 402
= 1 3958
addS 17 1
law 3962
refl 3943
law 3964
subst 3961 3943 2871 3963 3965
subst 2874 3943 9 3960 3966
mp 3955 3957 3967
mp 36 402 3968
intro 3969
intro 3970
gen 3971
mp 3947 3954 3972
gen 3973
gen 3974
mp 41 3942 3975
intro 3976
+ 98 18
= 3978 1
+ 3607 5
= 3980 1
+ 3398 1
+ 17 98
+ 3983 1
+ 17 99
= 3984 3985
spec 3376 17 3377
spec 3986 1 3987
= 3980 13
spec 2887 5 2888
refl 19
law 3991
subst 3989 18 3398 3990 3992
subst 3981 3982 31 3988 3993
= 1 3980
+ 3607 1
+ 98 25
= 3996 3997
= 3509 3419
all 3999
spec 23 17 402
spec 4000 5 4001
spec 3998 1 4002
subst 3995 19 20 4003 3992
subst 3979 19 31 3994 4004
gen 4005
gen 4006
gen 4007
mp 35 3977 4008
intro 4009
+ 17 13
+ 121 17
= 1 4012
spec 4000 1 4001
spec 3375 5 4014
refl 26
law 4016
subst 4013 26 4011 4015 4017
= 3978 99
refl 20
law 4020
subst 4019 8 13 2797 4021
subst 3979 4011 26 4018 4022
subst 3981 20 26 4023 4003
gen 4024
gen 4025
gen 4026
mp 30 4010 4027
intro 4028
+ 18 170
+ 17 2763
= 4030 4031
imp 21 4032
all 4033
+ 8 0
+ 5 654
= 4035 4036
ind 21
+ 18 0
= 4039 1
= 18 25
= 1 656
refl 654
law 4043
subst 4042 654 1 660 4044
refl 8
law 4046
subst 4041 1 654 4045 4047
add0 8
law 4049
subst 4040 8 4036 4048 4050
mp 4037 4038 4051
+ 3607 6
= 4053 1
s 19
s 3980
= 4056 1
s 20
s 3978
= 4059 1
+ 17 9
+ 98 3690
= 4062 99
= 1 2777
subst 4064 2763 9 3737 2844
refl 4061
law 4066
subst 4063 9 2763 4065 4067
= 1 4062
addS 17 8
law 4070
subst 4069 4061 4058 4071 4067
subst 4060 4061 4031 4068 4072
= 4056 170
refl 4055
law 4075
subst 4074 19 20 402 4076
subst 4057 4058 4031 4073 4077
addS 18 1
law 4079
subst 4054 4055 4031 4078 4080
intro 4081
gen 4082
mp 4034 4052 4083
gen 4084
gen 4085
mp 24 4029 4086
intro 4087
+ 170 5
= 2763 4089
imp 14 4090
all 4091
= 654 2
ind 14
+ 0 5
= 1 4095
refl 2
law 4097
subst 4096 2 1 1030 4098
subst 3583 1 2 4099 660
mp 4093 4094 4100
= 3690 1
s 13
+ 6 17
= 1 4104
spec 11 1 402
spec 10 5 4106
refl 4089
law 4108
subst 4105 4089 4103 4107 4109
= 3690 170
refl 9
law 4112
subst 4111 8 13 402 4113
subst 4102 4103 4089 4110 4114
subst 2778 9 4089 4115 3737
intro 4116
gen 4117
mp 4092 4101 4118
gen 4119
mp 16 4088 4120
intro 4121
+ 6 170
s 2763
= 4123 4124
imp 10 4125
all 4126
+ 170 0
= 4128 655
ind 10
+ 6 0
= 4131 1
subst 2716 1 654 4045 2739
add0 170
law 4134
subst 4132 170 655 4133 4135
mp 4129 4130 4136
+ 145 6
= 4138 1
s 7
s 2779
= 4141 1
s 9
s 3690
= 4144 170
refl 4143
law 4146
subst 4145 9 2763 4065 4147
= 4141 170
refl 4140
law 4150
subst 4149 7 9 402 4151
subst 4142 4143 4124 4148 4152
addS 6 1
law 4154
subst 4139 4140 4124 4153 4155
intro 4156
gen 4157
mp 4127 4137 4158
gen 4159
mp 12 4122 4160
intro 4161
+ 0 170
= 4163 170
imp 3 4164
all 4165
+ 0 0
= 4167 0
ind 3
add0 0
law 4170
mp 4168 4169 4171
+ 0 6
= 4173 1
s 2
s 4095
= 4176 170
refl 4175
law 4178
subst 4177 2 1 402 4179
addS 0 1
law 4181
subst 4174 4175 170 4180 4182
intro 4183
gen 4184
mp 4166 4172 4185
mp 4 4162 4186"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ n2) = (n0 + n1)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n3) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((n0 + n5) = (n1 * n4)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ n2) = (n0 + n1)) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n3) + n5) = n2))))) → ((∃ n5 : Nat, ((n0 + n5) = (n1 * n4))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) :=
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
