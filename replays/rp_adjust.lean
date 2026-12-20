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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 11 6
all 12
imp 13 6
+ 10 2
= 15 4
imp 16 6
all 17
imp 18 6
* 10 2
v n3
= 20 21
imp 22 6
all 23
imp 24 6
imp 19 25
imp 14 26
all 27
s 10
+ 29 2
= 30 21
imp 31 6
all 32
imp 33 6
v n4
* 29 35
s 36
* 37 2
s 21
* 39 35
s 40
* 41 4
s 42
= 38 43
imp 44 6
all 45
imp 46 6
imp 34 47
all 48
imp 49 6
all 50
imp 51 6
imp 28 52
imp 9 53
all 54
all 55"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
+ 112 5
+ 146 1
= 147 18
imp 148 89
all 149
imp 150 89
imp 151 117
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 89
all 159
imp 160 89
imp 108 161
all 162
all 163
= 7 5
imp 165 89
all 166
imp 167 89
imp 168 89
all 169
= 157 5
imp 171 89
all 172
imp 173 89
imp 104 89
imp 174 175
all 176
all 177
= 1 0
imp 179 89
s 1
= 5 181
imp 182 89
all 183
imp 184 89
imp 180 185
all 186
imp 175 174
imp 108 188
all 189
all 190
+ 51 1
= 192 6
imp 193 89
all 194
imp 195 89
all 196
= 192 5
imp 198 89
all 199
imp 200 89
imp 201 185
all 202
* 5 5
* 5 204
s 205
= 58 206
imp 207 89
all 208
imp 209 89
imp 201 210
all 211
= 192 17
imp 213 89
all 214
imp 215 89
= 192 69
imp 217 89
all 218
imp 219 89
imp 201 220
imp 216 221
all 222
all 223
* 112 17
* 225 59
* 135 70
= 226 227
all 228
all 229
all 230
all 231
= 192 127
imp 233 89
all 234
imp 235 89
= 8 127
imp 237 89
all 238
imp 239 89
v n5
= 59 241
imp 242 89
all 243
imp 244 89
imp 240 245
imp 201 246
all 247
= 25 112
imp 249 89
all 250
imp 251 89
= 7 17
imp 253 89
all 254
imp 255 89
* 156 241
s 257
* 258 5
s 112
* 260 241
s 261
* 262 1
s 263
= 259 264
imp 265 89
all 266
imp 267 89
imp 268 89
all 269
imp 270 89
imp 256 271
imp 252 272
imp 248 273
imp 236 274
all 275
all 276
all 277
all 278
s 70
* 5 280
+ 281 1
* 17 282
s 283
s 69
* 285 280
= 284 286
all 287
all 288
all 289
* 112 1
= 291 17
imp 292 89
all 293
imp 294 89
= 291 69
imp 296 89
all 297
imp 298 89
imp 295 299
all 300
all 301
all 302
imp 161 108
all 304
all 305
= 8 17
imp 307 89
all 308
imp 309 89
= 7 112
imp 311 89
all 312
imp 313 89
* 6 241
s 315
* 316 1
s 127
* 318 241
s 319
* 320 17
s 321
= 317 322
imp 323 89
all 324
imp 325 89
imp 314 326
all 327
imp 328 89
all 329
imp 330 89
imp 310 331
all 332
hyp
spec 332 1 334
spec 92 1 334
mp 92 335 336
intro 337
= 7 260
imp 339 89
all 340
imp 341 89
imp 342 326
all 343
imp 344 89
all 345
imp 346 89
imp 256 347
imp 332 348
all 349
= 7 0
imp 351 89
all 352
imp 353 89
* 6 127
s 355
* 356 1
* 260 127
s 358
* 359 17
s 360
= 357 361
imp 362 89
all 363
imp 364 89
imp 354 365
all 366
imp 367 89
all 368
imp 369 89
imp 97 370
ind 332
* 6 112
s 373
* 374 1
* 156 112
s 376
* 377 0
s 378
= 375 379
imp 380 89
all 381
imp 382 89
imp 354 383
all 384
spec 368 0 334
spec 169 1 334
= 157 0
imp 388 89
all 389
imp 390 89
imp 97 174
imp 391 392
+ 260 1
= 394 17
imp 395 89
all 396
imp 397 89
= 394 5
imp 399 89
all 400
imp 401 89
imp 108 402
imp 398 403
all 404
spec 125 181 334
spec 405 0 406
spec 393 1 407
mp 354 408 334
spec 97 1 334
mp 97 409 410
mp 168 387 411
intro 412
dne 413
intro 414
gen 415
mp 385 386 416
intro 417
intro 418
mp 371 372 419
= 25 156
imp 421 89
all 422
imp 423 89
imp 174 108
imp 424 425
spec 125 1 334
spec 124 181 427
spec 426 5 428
spec 102 1 334
mp 102 429 430
mp 256 431 334
mp 310 334 432
= 7 318
imp 434 89
all 435
imp 436 89
v n6
* 6 438
s 439
* 440 1
s 241
* 442 438
s 443
* 444 17
s 445
= 441 446
imp 447 89
all 448
imp 449 89
imp 437 450
all 451
imp 452 89
all 453
imp 454 89
* 262 5
* 320 1
s 457
= 456 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
= 157 112
imp 465 89
all 466
imp 467 89
= 113 112
imp 469 89
all 470
imp 471 89
= 192 241
imp 473 89
all 474
imp 475 89
= 8 241
imp 477 89
all 478
imp 479 89
= 59 438
imp 481 89
all 482
imp 483 89
imp 480 484
imp 201 485
all 486
= 128 127
imp 488 89
all 489
imp 490 89
= 7 127
imp 492 89
all 493
imp 494 89
* 156 438
s 496
* 497 5
* 444 1
s 499
= 498 500
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 495 507
imp 491 508
imp 487 509
imp 476 510
= 192 438
imp 512 89
all 513
imp 514 89
= 8 438
imp 516 89
all 517
imp 518 89
v n7
= 59 520
imp 521 89
all 522
imp 523 89
imp 519 524
imp 201 525
all 526
= 25 241
imp 528 89
all 529
imp 530 89
* 156 520
s 532
* 533 5
* 260 520
s 535
* 536 1
s 537
= 534 538
imp 539 89
all 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 256 545
imp 531 546
imp 527 547
imp 515 548
all 549
= 192 520
imp 551 89
all 552
imp 553 89
v n8
= 59 555
imp 556 89
all 557
imp 558 89
imp 240 559
imp 201 560
all 561
* 156 555
s 563
* 564 5
* 260 555
s 566
* 567 1
s 568
= 565 569
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 256 576
imp 252 577
imp 562 578
imp 554 579
all 580
all 581
spec 278 112 334
spec 582 17 583
spec 550 17 584
spec 511 5 585
mp 236 586 334
mp 248 587 334
spec 92 17 334
mp 472 588 589
mp 468 590 334
= 7 442
imp 592 89
all 593
imp 594 89
* 6 520
s 596
* 597 1
s 438
* 599 520
s 600
* 601 17
s 602
= 598 603
imp 604 89
all 605
imp 606 89
imp 595 607
all 608
imp 609 89
all 610
imp 611 89
= 7 599
imp 613 89
all 614
imp 615 89
* 6 555
s 617
* 618 1
s 520
* 620 555
s 621
* 622 17
s 623
= 619 624
imp 625 89
all 626
imp 627 89
imp 616 628
all 629
imp 630 89
all 631
imp 632 89
* 127 603
+ 634 17
* 601 635
s 636
= 598 637
imp 638 89
all 639
imp 640 89
imp 595 641
all 642
* 17 458
+ 644 1
spec 631 645 334
* 564 1
= 647 5
imp 648 89
all 649
imp 650 89
* 444 112
s 652
* 444 5
s 654
* 653 655
* 112 655
+ 657 5
* 444 658
s 659
= 1 637
* 601 1
s 662
* 127 663
+ 664 1
* 601 665
s 666
* 601 127
s 668
* 669 663
= 667 670
* 622 1
s 672
* 5 673
+ 674 1
* 622 675
s 676
* 622 5
s 678
* 679 673
= 677 680
all 681
spec 289 444 334
spec 682 112 683
spec 671 5 684
refl 660
law 686
subst 661 660 656 685 687
= 1 127
imp 689 89
* 669 603
= 598 691
imp 692 89
all 693
imp 694 89
= 598 669
imp 696 89
all 697
imp 698 89
* 622 241
s 700
= 647 701
imp 702 89
all 703
imp 704 89
* 701 5
= 647 706
imp 707 89
all 708
imp 709 89
imp 705 710
v n9
* 260 712
s 713
* 714 1
= 715 17
imp 716 89
all 717
imp 718 89
= 715 69
imp 720 89
all 721
imp 722 89
imp 719 723
all 724
* 181 438
s 726
spec 302 727 334
spec 725 653 728
spec 711 655 729
= 7 241
imp 731 89
all 732
imp 733 89
= 7 438
imp 735 89
all 736
imp 737 89
= 619 701
imp 739 89
all 740
imp 741 89
imp 738 742
spec 743 1 334
spec 190 1 334
spec 189 127 745
spec 305 1 334
spec 304 127 747
mp 595 748 334
mp 480 746 749
mp 690 750 334
mp 734 744 751
mp 699 730 752
mp 695 334 753
intro 754
* 622 112
s 756
* 701 757
= 619 758
imp 759 89
all 760
imp 761 89
= 1 5
refl 1
law 764
subst 763 1 127 334 765
* 599 555
s 767
* 768 1
= 769 5
imp 770 89
all 771
imp 772 89
* 655 653
= 1 691
* 669 1
* 1 669
= 776 777
spec 66 653 334
spec 778 655 779
refl 656
law 781
subst 775 656 774 780 782
* 442 520
s 784
* 785 1
= 786 603
imp 787 89
all 788
imp 789 89
= 769 757
imp 791 89
all 792
imp 793 89
* 757 5
= 769 795
imp 796 89
all 797
imp 798 89
imp 794 799
* 620 712
s 801
* 802 1
= 803 17
imp 804 89
all 805
imp 806 89
= 803 69
imp 808 89
all 809
imp 810 89
imp 807 811
all 812
* 318 438
s 814
spec 302 815 334
spec 813 655 816
spec 800 653 817
* 815 17
= 819 655
spec 788 17 334
mp 820 821 334
intro 822
mp 790 818 823
subst 773 774 656 783 824
subst 762 127 1 766 825
mp 695 334 826
intro 827
mp 690 755 828
intro 829
dne 830
subst 651 656 660 688 831
intro 832
gen 833
mp 643 646 834
intro 835
mp 633 334 836
intro 837
gen 838
mp 461 334 839
intro 840
dne 841
mp 612 334 842
intro 843
gen 844
mp 464 591 845
intro 846
dne 847
mp 455 334 848
intro 849
gen 850
mp 330 433 851
intro 852
dne 853
intro 854
intro 855
gen 856
mp 350 420 857
mp 333 338 858
intro 859
intro 860
gen 861
gen 862
intro 863
+ 17 51
+ 865 1
+ 5 51
= 866 867
imp 868 89
all 869
imp 870 89
+ 127 5
+ 872 1
= 873 18
imp 874 89
all 875
imp 876 89
= 128 17
imp 878 89
all 879
imp 880 89
imp 877 881
all 882
spec 154 5 334
spec 883 1 884
spec 152 51 885
= 157 867
imp 887 89
all 888
imp 889 89
= 866 156
imp 891 89
all 892
imp 893 89
+ 112 51
+ 895 1
= 896 260
imp 897 89
all 898
imp 899 89
= 896 5
imp 901 89
all 902
imp 903 89
imp 402 904
imp 900 905
+ 1 51
+ 127 51
+ 908 1
= 909 17
imp 910 89
all 911
imp 912 89
= 909 5
imp 914 89
all 915
imp 916 89
imp 108 917
imp 913 918
all 919
spec 125 867 334
spec 920 6 921
spec 906 907 922
= 867 6
= 865 1
imp 925 904
spec 110 867 334
spec 926 6 927
+ 51 5
= 1 156
= 156 1
= 25 42
spec 15 5 334
spec 932 51 933
= 1 865
+ 5 0
s 936
+ 17 0
s 938
= 939 181
add0 5
law 941
refl 937
law 943
subst 940 936 5 942 944
addS 5 0
law 946
subst 925 937 6 945 947
refl 867
law 949
subst 935 867 6 948 950
subst 931 867 929 934 951
refl 6
law 953
subst 930 6 929 952 954
subst 925 929 6 955 934
mp 924 928 956
mp 894 923 957
= 7 867
imp 959 89
all 960
imp 961 89
= 394 156
imp 963 89
all 964
imp 965 89
imp 174 402
imp 966 967
+ 318 1
= 969 17
imp 970 89
all 971
imp 972 89
= 969 5
imp 974 89
all 975
imp 976 89
imp 108 977
imp 973 978
all 979
spec 125 6 334
spec 980 181 981
spec 968 907 982
mp 161 983 334
= 181 907
= 6 1
imp 986 174
spec 110 181 334
spec 987 907 988
= 1 867
spec 15 1 334
spec 14 51 991
refl 907
law 993
subst 990 907 192 992 994
= 867 1
+ 1 0
s 997
= 937 181
add0 1
law 1000
refl 998
law 1002
subst 999 997 1 1001 1003
addS 1 0
law 1005
subst 996 998 181 1004 1006
subst 990 907 181 1007 994
subst 986 907 192 992 1008
subst 986 192 907 995 1009
mp 985 989 1010
mp 962 984 1011
mp 890 958 1012
mp 871 886 1013
intro 1014
gen 1015
gen 1016
mp 306 864 1017
intro 1018
* 127 1
= 1020 225
imp 1021 89
all 1022
imp 1023 89
* 112 64
= 1025 69
spec 1022 64 334
* 5 17
* 127 1028
= 1029 1
* 291 5
* 127 5
* 1032 17
* 1 17
= 1033 1034
refl 1031
law 1036
subst 1035 291 17 334 1037
= 1 1033
* 1032 1
* 127 59
= 1040 1041
* 241 5
* 1043 1
* 241 59
= 1044 1045
all 1046
spec 86 112 334
spec 1047 1 1048
spec 1042 5 1049
subst 1039 1031 1025 1050 1037
subst 1030 1031 69 1038 1051
mp 1026 1027 1052
intro 1053
mp 1024 334 1054
intro 1055
gen 1056
mp 294 334 1057
intro 1058
dne 1059
intro 1060
gen 1061
gen 1062
gen 1063
mp 303 1019 1064
intro 1065
s 135
* 17 1067
+ 1068 5
* 112 1069
s 1070
= 1071 1
* 17 17
* 5 1073
* 1 1074
+ 1034 1028
+ 1075 1076
+ 51 1077
s 225
* 1079 1067
= 1 1080
= 1080 1
+ 51 1028
+ 51 1034
* 1083 1084
* 17 112
+ 51 1086
* 5 112
+ 51 1088
* 1087 1089
= 1090 1
+ 1075 1028
+ 1084 1092
* 112 112
* 17 1094
* 5 1095
+ 1096 1086
+ 1089 1097
= 1098 1
+ 1034 1092
+ 51 1100
+ 1088 1097
+ 51 1102
= 1103 192
+ 1096 1
+ 1088 1105
+ 1088 1
+ 1096 1107
= 1106 1108
* 17 127
+ 1110 8
+ 1110 1
+ 5 1112
= 1111 1113
all 1114
spec 34 1034 334
spec 1115 1075 1116
spec 1109 1028 1117
refl 1101
law 1119
subst 1104 1100 1077 1118 1120
+ 1089 1
+ 51 1107
= 1122 1123
+ 929 1
+ 51 8
= 1125 1126
all 1127
spec 23 51 334
spec 1128 1034 1129
spec 1124 1092 1130
subst 1099 1101 1078 1121 1131
* 51 1084
* 1028 1084
+ 1133 1134
* 51 1089
* 1086 1089
+ 1136 1137
= 1138 1
+ 1084 1134
+ 1089 1137
= 1141 1122
= 1137 1
+ 1028 1075
+ 1086 1
+ 1 1086
= 1145 1146
spec 15 1028 334
spec 1147 1075 1148
* 1028 51
* 1028 1034
+ 1150 1151
* 1086 51
* 1086 1088
+ 1153 1154
= 1155 1
+ 1028 1151
+ 1086 1154
= 1158 1145
= 1154 1
* 1 1073
* 5 1161
* 5 1094
* 17 1163
= 1164 1
* 64 1073
* 1028 1
* 5 70
= 1167 1168
spec 86 1 334
spec 85 5 1170
spec 1169 1073 1171
* 59 1073
* 69 1094
* 1 1094
= 1174 1175
= 70 1034
spec 66 5 334
spec 1177 1 1178
refl 1173
law 1180
subst 1176 59 64 1179 1181
= 1 1174
* 135 1
* 112 59
= 1184 1185
all 1186
spec 86 5 334
spec 1187 1 1188
spec 84 1073 1189
subst 1183 1173 1162 1190 1181
subst 1165 1173 1166 1182 1191
subst 1165 1166 1075 1172 1192
* 17 1034
* 5 1194
* 112 1088
* 17 1196
= 1197 70
= 1196 1
* 1034 17
* 1088 1
* 5 291
= 1201 1202
spec 85 17 1170
spec 1203 17 1204
* 70 17
* 135 112
* 1 112
= 1207 1208
= 291 1208
spec 66 17 334
spec 1210 1 1211
refl 1206
law 1213
subst 1209 70 1034 1212 1214
= 1 1207
all 1042
spec 86 17 334
spec 1217 1 1218
spec 1186 17 1219
subst 1216 1206 1194 1220 1214
subst 1199 1206 1200 1215 1221
subst 1199 1200 1161 1205 1222
refl 1195
law 1224
subst 1198 1194 1161 1223 1225
* 1086 1
* 17 291
= 1227 1228
spec 1187 17 1188
spec 1229 1034 1230
subst 1160 1195 1162 1226 1231
subst 1160 1162 1075 1193 1232
refl 1157
law 1234
subst 1159 1151 1075 1233 1235
+ 1 1154
= 1155 1237
spec 53 1028 334
refl 1152
law 1240
subst 1238 1150 1028 1239 1241
subst 1156 1157 1144 1236 1242
* 1086 192
+ 1153 1227
= 1244 1245
* 112 127
* 1247 8
* 1247 5
* 1247 1
+ 1249 1250
= 1248 1251
all 1252
spec 74 1028 334
spec 1253 51 1254
spec 1246 1034 1255
subst 1143 1152 1144 1243 1256
subst 1143 1144 1092 1149 1257
refl 1140
law 1259
subst 1142 1134 1092 1258 1260
+ 1 1137
= 1138 1262
= 1136 1
* 51 51
* 51 1034
+ 1265 1266
* 51 1088
+ 1265 1268
= 1269 1
+ 51 1266
+ 51 1268
= 1272 192
spec 56 1034 334
refl 1271
law 1275
subst 1273 1266 1034 1274 1276
+ 1 1268
= 1269 1278
spec 56 51 334
refl 1267
law 1281
subst 1279 1265 51 1280 1282
subst 1270 1271 1084 1277 1283
* 51 192
+ 1265 55
= 1285 1286
* 51 8
* 51 5
+ 1289 55
= 1288 1290
all 1291
spec 74 51 334
spec 1292 51 1293
spec 1287 1034 1294
subst 1264 1267 1084 1284 1295
refl 1135
law 1297
subst 1263 1133 1084 1296 1298
subst 1139 1140 1093 1261 1299
* 1087 1
+ 55 1227
= 1301 1302
* 929 1
+ 55 59
= 1304 1305
all 1306
spec 80 51 334
spec 1307 1028 1308
spec 1303 1084 1309
subst 1091 1135 1093 1300 1310
subst 1091 1093 1078 1132 1311
* 1083 280
* 1087 1067
= 1314 1301
= 1067 1
+ 1034 51
+ 1 1088
= 1107 1318
spec 15 1034 334
spec 1319 51 1320
s 1034
+ 1088 51
= 1 1323
= 1323 1
+ 1034 0
s 1326
+ 1088 0
s 1328
= 1329 181
add0 1034
law 1331
refl 1327
law 1333
subst 1330 1326 1034 1332 1334
addS 1034 0
law 1336
subst 1325 1327 1322 1335 1337
refl 1317
law 1339
subst 1324 1317 1322 1338 1340
= 1067 181
refl 280
law 1343
subst 1342 70 1034 1212 1344
subst 1316 1322 1317 1341 1345
subst 1316 1317 1084 1321 1346
refl 1313
law 1348
subst 1315 280 1084 1347 1349
* 1 1067
= 1080 1351
= 1079 1
+ 1028 51
spec 1147 51 1148
s 1028
+ 1086 51
= 1 1357
= 1357 1
+ 1028 0
s 1360
+ 1086 0
s 1362
= 1363 181
add0 1028
law 1365
refl 1361
law 1367
subst 1364 1360 1028 1366 1368
addS 1028 0
law 1370
subst 1359 1361 1356 1369 1371
refl 1354
law 1373
subst 1358 1354 1356 1372 1374
= 1079 181
spec 1210 5 1211
refl 285
law 1378
subst 1376 69 1028 1377 1379
subst 1353 1356 1354 1375 1380
subst 1353 1354 1083 1355 1381
refl 286
law 1383
subst 1352 285 1083 1382 1384
subst 1082 1313 1085 1350 1385
subst 1082 1085 1078 1312 1386
subst 1081 286 1078 1387 1384
+ 1077 51
+ 1088 1086
+ 1096 1390
+ 1391 51
= 1392 1
+ 51 1076
+ 1075 1394
+ 1096 192
+ 51 1105
= 1396 1397
* 127 127
* 112 1399
* 17 1400
+ 1401 8
+ 1401 1
+ 5 1403
= 1402 1404
all 1405
spec 34 1075 334
spec 1406 51 1407
spec 1398 1076 1408
+ 1076 51
+ 1075 1410
+ 1390 51
+ 1096 1412
= 1413 1105
= 1412 1
+ 1034 1083
+ 1088 192
= 1417 1123
spec 1115 51 1116
spec 1418 1028 1419
+ 1034 1354
+ 1088 1357
= 1422 1107
refl 1421
law 1424
subst 1423 1354 1083 1355 1425
+ 1390 1
+ 1088 1145
= 1427 1428
+ 1110 5
+ 1430 1
= 1431 1111
all 1432
spec 23 1034 334
spec 1433 1028 1434
spec 1429 51 1435
subst 1415 1421 1416 1426 1436
subst 1415 1416 1394 1420 1437
refl 1411
law 1439
subst 1414 1410 1394 1438 1440
+ 1391 1
+ 1096 1427
= 1442 1443
+ 1401 5
+ 1445 1
= 1446 1402
all 1447
spec 23 1075 334
spec 1448 1076 1449
spec 1444 51 1450
subst 1393 1411 1395 1441 1451
subst 1393 1395 1078 1409 1452
s 1077
= 1 1392
+ 1077 0
s 1456
+ 1391 0
s 1458
= 1459 181
add0 1077
law 1461
refl 1457
law 1463
subst 1460 1456 1077 1462 1464
addS 1077 0
law 1466
subst 1393 1457 1454 1465 1467
refl 1389
law 1469
subst 1455 1389 1454 1468 1470
= 1071 181
= 1070 1
* 1 1028
+ 1474 5
+ 1 1475
* 17 1476
* 5 1086
+ 1478 17
+ 5 1479
* 112 1480
= 1481 1
* 17 1475
+ 70 1483
* 112 1479
+ 135 1485
= 1486 1
+ 1034 1483
+ 1088 1485
= 1489 1107
= 1485 1
* 17 1474
+ 1492 69
* 112 1478
+ 1494 225
= 1495 1
+ 1075 69
+ 1096 225
= 1498 1105
refl 1497
law 1500
subst 1499 69 1028 1377 1501
+ 1 225
= 1495 1503
= 1494 1
* 17 1028
* 1 1506
* 112 1086
* 5 1508
= 1509 59
= 1508 1
* 1028 17
spec 1229 17 1230
* 69 17
* 225 112
= 1515 1208
refl 1514
law 1517
subst 1516 69 1028 1377 1518
= 1 1515
* 225 1
* 112 70
= 1521 1522
spec 1217 5 1218
spec 1523 17 1524
subst 1520 1514 1506 1525 1518
subst 1511 1514 1512 1519 1526
subst 1511 1512 1074 1513 1527
refl 1507
law 1529
subst 1510 1506 1074 1528 1530
* 1034 1028
spec 1203 1028 1204
* 70 1028
* 135 1086
* 1 1086
= 1535 1536
refl 1534
law 1538
subst 1537 70 1034 1212 1539
= 1 1535
spec 1186 1028 1219
subst 1541 1534 1492 1542 1539
subst 1505 1534 1532 1540 1543
subst 1505 1532 1507 1533 1544
subst 1505 1507 1075 1531 1545
refl 1493
law 1547
subst 1504 1492 1075 1546 1548
subst 1496 1497 1092 1502 1549
+ 1478 1
* 112 1551
+ 1494 291
= 1552 1553
* 127 8
+ 1032 1020
= 1555 1556
all 1557
spec 74 17 334
spec 1558 1474 1559
spec 1554 5 1560
subst 1491 1493 1092 1550 1561
refl 1488
law 1563
subst 1490 1483 1092 1562 1564
+ 1 1485
= 1486 1566
refl 1484
law 1568
subst 1567 70 1034 1212 1569
subst 1487 1488 1100 1565 1570
* 112 8
+ 135 291
= 1572 1573
spec 1558 1 1559
spec 1574 1475 1575
subst 1482 1484 1100 1571 1576
subst 1482 1100 1077 1118 1577
= 1070 291
= 1069 1
+ 1475 1
+ 1479 5
= 1582 1
+ 1474 13
+ 1478 8
+ 5 1551
= 1585 1586
* 17 1247
+ 1588 8
+ 1588 1
+ 5 1590
= 1589 1591
all 1592
spec 34 1474 334
spec 1593 1 1594
spec 1587 5 1595
+ 1474 8
+ 1478 18
= 1598 1551
spec 932 1 933
refl 1597
law 1601
subst 1599 8 13 1600 1602
+ 1479 1
+ 1478 25
= 1604 1605
+ 1588 5
+ 1607 1
= 1608 1589
all 1609
spec 23 1474 334
spec 1610 5 1611
spec 1606 1 1612
subst 1583 1597 1584 1603 1613
subst 1583 1584 1476 1596 1614
= 1069 13
= 1068 1
* 5 1084
* 17 1089
= 1619 1
+ 5 1474
spec 932 1474 933
* 5 51
* 5 1034
+ 1623 1624
* 17 51
* 17 1088
+ 1626 1627
= 1628 1
+ 5 1624
+ 17 1627
= 1631 25
= 1627 1
* 64 17
spec 1169 17 1171
* 59 17
* 69 112
= 1637 1208
refl 1636
law 1639
subst 1638 59 64 1179 1640
= 1 1637
spec 84 17 1189
subst 1642 1636 1624 1643 1640
subst 1633 1636 1634 1641 1644
subst 1633 1634 1474 1635 1645
refl 1630
law 1647
subst 1632 1624 1474 1646 1648
+ 1 1627
= 1628 1650
spec 53 5 334
refl 1625
law 1653
subst 1651 1623 5 1652 1654
subst 1629 1630 1621 1649 1655
* 17 192
+ 1626 70
= 1657 1658
all 1574
spec 74 5 334
spec 1660 51 1661
spec 1659 1034 1662
subst 1620 1625 1621 1656 1663
subst 1620 1621 1475 1622 1664
= 1068 70
refl 281
law 1667
subst 1666 280 1084 1347 1668
subst 1617 1618 1475 1665 1669
refl 282
law 1671
subst 1616 281 1475 1670 1672
subst 1580 1581 1476 1615 1673
refl 283
law 1675
subst 1579 282 1476 1674 1676
subst 1473 1477 1077 1578 1677
refl 284
law 1679
subst 1472 283 1077 1678 1680
subst 1072 1454 1389 1471 1681
subst 1072 1389 1078 1453 1682
subst 1072 1078 286 1388 1683
gen 1684
gen 1685
gen 1686
mp 290 1066 1687
intro 1688
* 260 438
s 1690
* 1691 5
* 815 1
s 1693
= 1692 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
= 58 241
imp 1702 89
all 1703
spec 486 181 334
spec 196 1 334
mp 196 1705 1706
= 113 127
imp 1708 89
all 1709
imp 1710 89
= 157 127
imp 1712 89
all 1713
imp 1714 89
= 128 5
imp 1716 89
all 1717
imp 1718 89
imp 1719 174
imp 1715 1720
spec 405 17 406
spec 1721 112 1722
+ 181 5
= 1724 17
spec 312 5 334
+ 6 17
= 1727 1
+ 51 13
+ 156 5
= 1 1730
= 1730 1
+ 51 17
+ 1733 5
= 1734 1
+ 51 18
= 1736 192
refl 1126
law 1738
subst 1737 8 13 1600 1739
+ 1733 1
+ 51 25
= 1741 1742
spec 1128 5 1129
spec 1743 1 1744
subst 1735 1126 1729 1740 1745
= 1730 13
refl 7
law 1748
subst 1747 6 929 952 1749
subst 1732 1125 1729 1746 1750
subst 1731 7 1729 1751 1749
+ 192 5
spec 1128 1 1129
spec 1127 5 1754
= 1727 42
refl 1724
law 1757
subst 1756 181 192 1009 1758
subst 1728 1753 1729 1755 1759
subst 1728 1729 7 1752 1760
subst 1728 7 17 334 1761
mp 1725 1726 1762
intro 1763
mp 314 1723 1764
mp 1711 1765 334
mp 495 1707 1766
* 318 520
s 1768
* 1769 5
s 786
= 1770 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
* 1691 1
* 1690 1690
* 1690 1780
s 1781
= 1779 1782
imp 1783 89
all 1784
= 192 1690
imp 1786 89
all 1787
imp 1788 89
spec 211 257 334
= 192 260
imp 1791 89
all 1792
imp 1793 89
= 192 318
imp 1795 89
all 1796
imp 1797 89
* 318 5
= 192 1799
imp 1800 89
all 1801
imp 1802 89
imp 201 1803
imp 1798 1804
spec 223 156 334
spec 1805 241 1806
spec 196 17 334
mp 1794 1807 1808
mp 515 1809 334
mp 1789 1790 1810
* 442 555
s 1812
* 1813 5
s 769
= 1814 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
* 318 17
* 318 1768
* 1823 1824
+ 1825 5
* 1769 1826
= 1827 1771
imp 1828 89
all 1829
imp 1830 89
* 260 5
* 260 1690
* 1832 1833
+ 1834 1
spec 1820 1835 334
* 1691 1835
* 815 1834
s 1838
= 1837 1839
spec 1829 1834 334
= 1827 1
* 1691 1834
+ 1843 1779
* 1769 1825
+ 1845 1770
= 1846 1
+ 1843 1782
* 1768 1768
* 1768 1849
s 1850
+ 1845 1851
= 1852 1
* 496 1834
s 1854
+ 1843 1855
* 535 1825
s 1857
+ 1845 1858
= 1859 1
+ 1691 496
* 1861 1834
s 1862
+ 1769 535
* 1864 1825
s 1865
* 1 1825
s 1867
= 1866 1868
= 1 785
= 785 1
+ 260 156
* 1872 438
s 1873
+ 318 260
* 1875 520
s 1876
= 1877 1
+ 1690 496
s 1879
= 1 1864
+ 1769 1
+ 1768 1
s 1883
= 1882 1884
spec 11 1690 334
spec 1885 496 1886
refl 1861
law 1888
subst 1881 1861 1880 1887 1889
= 1877 181
* 1875 1
* 318 1
* 260 1
+ 1893 1894
= 1892 1895
+ 442 5
* 1897 1
* 442 1
+ 1899 59
= 1898 1900
all 1901
spec 80 260 334
spec 1902 156 1903
spec 1896 438 1904
refl 1874
law 1906
subst 1891 1873 1879 1905 1907
subst 1878 1880 1861 1890 1908
* 1 520
s 1910
= 785 1911
= 442 1
+ 260 17
s 1914
= 1 1875
addS 260 17
law 1917
refl 1872
law 1919
subst 1916 1872 1915 1918 1920
= 442 181
+ 318 112
= 1 1923
refl 1914
law 1925
subst 1924 1914 127 334 1926
refl 318
law 1928
subst 1922 127 1914 1927 1929
subst 1913 1915 1872 1921 1930
refl 815
law 1932
subst 1912 318 1872 1931 1933
subst 1871 1874 1861 1909 1934
subst 1870 815 1861 1935 1933
refl 1863
law 1937
subst 1869 1861 815 1936 1938
+ 1843 1854
s 1940
+ 1845 1857
s 1942
= 1943 181
= 1 1865
* 1864 1
* 1769 1
* 535 1
+ 1947 1948
= 1946 1949
+ 1813 5
* 1951 1
* 1813 1
+ 1953 59
= 1952 1954
all 1955
spec 80 1691 334
spec 1956 496 1957
spec 1950 1834 1958
refl 1862
law 1960
subst 1945 1862 1940 1959 1961
refl 1941
law 1963
subst 1944 1940 1862 1962 1964
addS 1843 1854
law 1966
subst 1860 1941 1863 1965 1967
subst 1860 1863 1839 1939 1968
+ 1845 181
= 1852 1970
= 1 1857
= 1857 1
* 156 1832
* 438 1833
* 1974 1975
* 520 1824
* 1 1977
= 1978 1850
* 260 1823
= 1 1980
= 1980 1
* 156 5
* 260 1983
* 260 17
* 318 1985
= 1986 1893
refl 1984
law 1988
subst 1987 1983 438 334 1989
+ 1478 1088
+ 1028 1991
+ 5 1992
= 1 1986
= 1986 1
+ 51 112
+ 5 1028
* 1996 1997
+ 51 127
+ 17 1086
* 1999 2000
= 2001 1
+ 1997 1991
+ 2000 1
+ 17 1145
= 2004 2005
+ 112 8
= 147 2007
all 2008
spec 23 5 334
spec 2009 1028 2010
spec 2006 1991 2011
* 51 1997
* 112 1997
+ 2013 2014
* 51 2000
* 127 2000
+ 2016 2017
= 2018 1
+ 1997 2014
+ 2000 2017
= 2021 2004
= 2017 1
+ 1088 1478
+ 1 1110
= 1112 2025
spec 15 1088 334
spec 2026 1478 2027
* 112 1028
+ 135 2029
* 127 1086
+ 133 2031
= 2032 1
+ 1088 2029
+ 1110 2031
= 2035 1112
= 2031 1
* 5 225
* 127 112
* 17 2039
= 2040 70
* 1 127
= 1020 2042
spec 66 112 334
spec 2043 17 2044
refl 2038
law 2046
subst 2041 225 1086 2045 2047
* 1088 17
* 1110 1
* 17 1020
= 2050 2051
spec 1187 112 1188
spec 2052 17 2053
* 135 17
* 133 112
= 2056 1208
spec 2043 5 2044
refl 2055
law 2059
subst 2057 135 1088 2058 2060
= 1 2056
* 133 1
* 127 70
= 2063 2064
spec 1047 5 1048
spec 2065 17 2066
subst 2062 2055 2029 2067 2060
subst 2037 2055 2049 2061 2068
subst 2037 2049 2038 2054 2069
subst 2037 2038 1478 2048 2070
refl 2034
law 2072
subst 2036 2029 1478 2071 2073
+ 1 2031
= 2032 2075
refl 2030
law 2077
subst 2076 135 1088 2058 2078
subst 2033 2034 2024 2074 2079
* 127 25
+ 133 1020
= 2081 2082
* 241 8
* 241 1
+ 1043 2085
= 2084 2086
all 2087
spec 74 112 334
spec 2088 5 2089
spec 2083 1028 2090
subst 2023 2030 2024 2080 2091
subst 2023 2024 1991 2028 2092
refl 2020
law 2094
subst 2022 2014 1991 2093 2095
+ 1 2017
= 2018 2097
= 2016 1
* 51 1028
+ 1289 2100
* 51 17
* 51 1086
+ 2102 2103
= 2104 1
+ 5 2100
+ 17 2103
= 2107 25
spec 56 1028 334
refl 2106
law 2110
subst 2108 2100 1028 2109 2111
+ 1 2103
= 2104 2113
spec 56 5 334
refl 2101
law 2116
subst 2114 1289 5 2115 2117
subst 2105 2106 1997 2112 2118
* 51 25
+ 2102 55
= 2120 2121
spec 1292 5 1293
spec 2122 1028 2123
subst 2099 2101 1997 2119 2124
refl 2015
law 2126
subst 2098 2013 1997 2125 2127
subst 2019 2020 2003 2096 2128
* 1999 1
+ 55 1020
= 2130 2131
spec 1307 112 1308
spec 2132 1997 2133
subst 2002 2015 2003 2129 2134
subst 2002 2003 1993 2012 2135
* 1996 1983
* 1999 1985
= 2138 2130
= 1985 1
* 1733 5
* 1996 17
= 2142 1
+ 1289 69
+ 2102 225
= 2145 1
+ 5 69
+ 17 225
= 2148 25
refl 2147
law 2150
subst 2149 69 1028 1377 2151
= 2145 1503
refl 2144
law 2154
subst 2153 1289 5 2115 2155
subst 2146 2147 1997 2152 2156
* 1996 1
+ 55 291
= 2158 2159
spec 1307 17 1308
spec 2160 5 2161
subst 2143 2144 1997 2157 2162
= 1985 1034
= 260 1
+ 1 112
= 113 2166
spec 15 17 334
spec 2167 51 2168
= 1 895
= 895 1
+ 112 0
s 2172
= 2173 181
add0 17
law 2175
refl 939
law 2177
subst 2174 938 17 2176 2178
addS 17 0
law 2180
subst 2171 939 156 2179 2181
refl 865
law 2183
subst 2170 865 156 2182 2184
subst 2165 865 1733 2169 2185
refl 1983
law 2187
subst 2164 156 1733 2186 2188
subst 2140 2141 1997 2163 2189
refl 2137
law 2191
subst 2139 1983 1997 2190 2192
* 1 1985
= 1986 2194
= 318 1
+ 1 127
= 128 2197
spec 15 112 334
spec 2198 51 2199
= 1 908
= 908 1
+ 127 0
s 2203
= 2204 181
add0 112
law 2206
refl 2173
law 2208
subst 2205 2172 112 2207 2209
addS 112 0
law 2211
subst 2202 2173 260 2210 2212
refl 895
law 2214
subst 2201 895 260 2213 2215
subst 2196 895 1996 2200 2216
subst 2195 260 1996 2217 1989
subst 1995 2137 1998 2193 2218
subst 1995 1998 1993 2136 2219
subst 1994 1984 1993 2220 1989
+ 5 1088
* 1733 2222
+ 17 1110
* 1996 2224
= 2225 1
+ 1028 1478
+ 2222 2227
+ 1086 1588
+ 2224 2229
= 2230 1
+ 1088 2227
+ 5 2232
+ 1110 2229
+ 17 2234
= 2235 25
= 2234 1
+ 1028 2024
+ 1110 1588
+ 1086 2239
= 2240 1145
refl 2238
law 2242
subst 2241 2024 1991 2028 2243
+ 1110 1145
+ 1086 1112
= 2245 2246
* 112 241
+ 2248 8
+ 2248 1
+ 5 2250
= 2249 2251
all 2252
spec 34 1088 334
spec 2253 1028 2254
spec 2247 1478 2255
subst 2237 2238 1992 2244 2256
refl 2233
law 2258
subst 2236 2232 1992 2257 2259
+ 2224 1
+ 17 1112
= 2261 2262
spec 2009 1088 2010
spec 2263 2227 2264
subst 2231 2233 1993 2260 2265
* 51 2222
* 17 2222
+ 2267 2268
* 51 2224
* 112 2224
+ 2270 2271
= 2272 1
+ 2222 2268
+ 2224 2271
= 2275 2261
= 2271 1
+ 69 1627
* 112 1110
+ 225 2279
= 2280 1
+ 1028 1627
+ 1086 2279
= 2283 1145
= 2279 1
* 1028 112
spec 1229 112 1230
* 225 127
= 2288 2042
refl 1637
law 2290
subst 2289 69 1028 1377 2291
= 1 2288
spec 1523 112 1524
subst 2293 1637 1627 2294 2291
subst 2285 1637 2286 2292 2295
subst 2285 2286 1478 2287 2296
refl 2282
law 2298
subst 2284 1627 1478 2297 2299
+ 1 2279
= 2280 2301
refl 2278
law 2303
subst 2302 69 1028 1377 2304
subst 2281 2282 2227 2300 2305
* 112 25
+ 225 291
= 2307 2308
spec 1558 5 1559
spec 2309 1088 2310
subst 2277 2278 2227 2306 2311
refl 2274
law 2313
subst 2276 2268 2227 2312 2314
+ 1 2271
= 2272 2316
= 2270 1
+ 1289 1268
* 51 1110
+ 2102 2320
= 2321 1
+ 5 1268
+ 17 2320
= 2324 25
spec 56 1088 334
refl 2323
law 2327
subst 2325 1268 1088 2326 2328
+ 1 2320
= 2321 2330
refl 2319
law 2332
subst 2331 1289 5 2115 2333
subst 2322 2323 2222 2329 2334
spec 2122 1088 2123
subst 2318 2319 2222 2335 2336
refl 2269
law 2338
subst 2317 2267 2222 2337 2339
subst 2273 2274 2228 2315 2340
spec 2160 2222 2161
subst 2226 2269 2228 2341 2342
subst 2226 2228 1993 2266 2343
* 1733 1832
* 1996 1823
= 2346 2158
= 1823 1
* 1996 5
* 1999 17
= 2350 1
+ 1289 135
+ 2102 133
= 2353 1
+ 5 135
+ 17 133
= 2356 25
refl 2355
law 2358
subst 2357 135 1088 2058 2359
+ 1 133
= 2353 2361
refl 2352
law 2363
subst 2362 1289 5 2115 2364
subst 2354 2355 2222 2360 2365
spec 2132 5 2133
subst 2351 2352 2222 2366 2367
= 1823 1034
refl 1832
law 2370
subst 2369 260 1996 2217 2371
subst 2348 2349 2222 2368 2372
refl 2345
law 2374
subst 2347 1832 2222 2373 2375
* 1 1823
= 1980 2377
refl 1974
law 2379
subst 2378 156 1733 2186 2380
subst 1982 2345 2223 2376 2381
subst 1982 2223 1993 2344 2382
subst 1982 1993 1984 2221 2383
subst 1982 1984 1690 1990 2384
subst 1981 1974 1690 2385 2380
* 1768 1
= 2387 1850
= 1 1977
= 1977 1
* 438 260
* 2391 1690
* 520 318
* 2393 1768
* 1 1768
= 2394 2395
* 520 1
= 2397 1910
spec 66 438 334
spec 2398 260 2399
refl 2392
law 2401
subst 2396 2391 1690 2400 2402
= 1 2394
* 2393 1
* 520 1893
= 2405 2406
* 555 5
* 2408 1
* 555 59
= 2409 2410
all 2411
spec 86 438 334
spec 2412 260 2413
spec 2407 1690 2414
subst 2404 2392 1975 2415 2402
subst 2390 2392 1780 2403 2416
refl 1975
law 2418
subst 2389 1975 1780 2417 2419
refl 1781
law 2421
subst 2388 1780 1975 2420 2422
subst 1979 1690 1974 2386 2423
* 1823 1
* 535 2425
* 1980 2397
= 2426 2427
* 318 555
* 2429 59
* 555 1
* 1799 2431
= 2430 2432
all 2433
* 442 17
* 2435 59
* 442 5
* 2437 70
= 2436 2438
all 2439
all 2440
spec 231 156 334
spec 2441 438 2442
spec 2434 1832 2443
spec 2428 1833 2444
subst 1973 1976 1781 2424 2445
refl 1854
law 2447
subst 1972 1854 1781 2446 2448
refl 1848
law 2450
subst 1971 1781 1854 2449 2451
subst 1853 1856 1839 1969 2452
+ 1845 1
= 1846 2454
refl 1844
law 2456
subst 2455 1779 1782 334 2457
subst 1847 1848 1839 2453 2458
+ 1825 1
* 1769 2460
+ 1845 1947
= 2461 2462
* 1813 8
+ 1814 1953
= 2464 2465
all 2466
spec 74 1691 334
spec 2467 1834 2468
spec 2463 1 2469
subst 1842 1844 1839 2459 2470
mp 1840 1841 2471
intro 2472
mp 1831 1836 2473
intro 2474
mp 1822 334 2475
intro 2476
gen 2477
mp 1785 1811 2478
intro 2479
dne 2480
mp 1778 334 2481
intro 2482
gen 2483
mp 1704 1767 2484
intro 2485
dne 2486
mp 1701 334 2487
intro 2488
gen 2489
mp 255 334 2490
intro 2491
dne 2492
intro 2493
intro 2494
intro 2495
intro 2496
gen 2497
gen 2498
gen 2499
gen 2500
mp 279 1689 2501
intro 2502
* 2039 69
= 2504 1
* 112 83
* 112 69
* 127 2507
= 2508 1
* 112 1168
* 133 135
= 1 2511
spec 2065 70 2066
refl 227
law 2514
subst 2512 227 2510 2513 2515
= 2508 1020
= 2507 1
* 17 135
= 1 2519
= 2519 1
= 2519 70
refl 1168
law 2523
subst 2522 70 1034 1212 2524
subst 2521 1624 1474 1646 2525
subst 2520 1168 1474 2526 2524
* 17 64
= 2029 1
* 1 69
= 2038 59
refl 2530
law 2532
subst 2531 69 1028 1377 2533
* 1034 5
spec 1203 5 1204
* 70 5
= 2055 1034
refl 2537
law 2539
subst 2538 70 1034 1212 2540
= 1 2055
spec 1186 5 1219
subst 2542 2537 2528 2543 2540
subst 2529 2537 2535 2541 2544
subst 2529 2535 2530 2536 2545
subst 2529 2530 1474 2534 2546
= 2507 291
refl 83
law 2549
subst 2548 59 64 1179 2550
subst 2518 2528 1474 2547 2551
subst 2518 1474 1168 2527 2552
refl 2506
law 2554
subst 2517 83 1168 2553 2555
subst 2509 2510 227 2516 2556
* 2039 1
* 127 291
= 2558 2559
spec 1047 17 1048
spec 2560 59 2561
subst 2505 2506 227 2557 2562
gen 2563
gen 2564
gen 2565
gen 2566
mp 232 2503 2567
intro 2568
+ 1265 1
= 2570 69
imp 2571 89
all 2572
imp 2573 89
= 192 1265
imp 2575 89
all 2576
imp 2577 89
= 2570 5
imp 2579 89
all 2580
imp 2581 89
imp 2582 201
imp 2578 2583
imp 108 201
imp 216 2585
all 2586
spec 125 51 334
spec 2587 1265 2588
spec 2584 59 2589
= 51 1265
= 51 1
imp 2592 201
spec 110 51 334
spec 2593 1265 2594
= 1 1265
refl 1265
law 2597
subst 2596 1265 51 1280 2598
mp 2591 2595 2599
mp 2578 2590 2600
= 192 112
imp 2602 89
all 2603
imp 2604 89
= 2570 135
imp 2606 89
all 2607
imp 2608 89
imp 201 2609
imp 2605 2610
+ 2102 1
= 2612 1032
imp 2613 89
all 2614
imp 2615 89
imp 108 2616
imp 236 2617
all 2618
= 2612 135
imp 2620 89
all 2621
imp 2622 89
imp 108 2623
imp 2605 2624
all 2625
all 2626
spec 144 51 334
spec 2627 5 2628
spec 2619 51 2629
spec 2611 1 2630
mp 216 2631 334
mp 201 2632 334
mp 2574 2601 2633
intro 2634
intro 2635
gen 2636
gen 2637
mp 224 2569 2638
intro 2639
spec 202 1 334
mp 201 2641 334
* 156 1
* 17 1073
s 2644
= 2643 2645
imp 2646 89
all 2647
imp 2648 89
s 59
* 6 2650
= 2651 206
spec 2647 2650 334
s 64
* 181 2654
* 1 1
* 1 2656
s 2657
= 2655 2658
= 1 17
refl 5
law 2661
subst 2660 5 181 334 2662
s 6
* 6 5
s 2665
* 2664 2666
= 2667 1
+ 2656 2657
+ 2656 2669
+ 2656 2670
+ 1 2671
+ 1 2672
+ 1 2673
+ 51 2674
+ 51 2675
* 181 181
* 181 2677
s 2678
* 6 6
* 6 2680
s 2681
= 1 2682
= 2682 1
+ 2675 51
+ 204 205
+ 204 2686
+ 204 2687
+ 5 2688
+ 5 2689
+ 5 2690
+ 51 2691
+ 2692 51
= 2693 1
+ 2674 51
+ 51 2695
+ 2691 51
+ 51 2697
= 2698 192
= 2697 1
+ 51 2673
+ 1 2701
+ 5 192
= 2703 1126
spec 34 1 334
spec 33 51 2705
spec 2704 2673 2706
+ 2673 51
+ 1 2708
+ 2690 51
+ 5 2710
= 2711 8
= 2710 1
+ 51 2672
+ 1 2714
spec 2704 2672 2706
+ 2672 51
+ 1 2717
+ 2689 51
+ 5 2719
= 2720 8
= 2719 1
+ 51 2671
+ 1 2723
spec 2704 2671 2706
+ 2671 51
+ 1 2726
+ 2688 51
+ 5 2728
= 2729 8
= 2728 1
+ 51 2670
+ 2656 2732
+ 204 192
+ 204 1
+ 51 2735
= 2734 2736
+ 1073 8
+ 1073 1
+ 5 2739
= 2738 2740
all 2741
spec 34 2656 334
spec 2742 51 2743
spec 2737 2670 2744
+ 2670 51
+ 2656 2746
+ 2687 51
+ 204 2748
= 2749 2735
= 2748 1
+ 51 2669
+ 2656 2752
spec 2737 2669 2744
+ 2669 51
+ 2656 2755
+ 2686 51
+ 204 2757
= 2758 2735
= 2757 1
+ 51 2657
+ 2656 2761
spec 2737 2657 2744
+ 2657 51
+ 2656 2764
+ 205 51
+ 204 2766
= 2767 2735
+ 205 1
+ 1 205
= 2769 2770
spec 15 2657 334
spec 2771 51 2772
refl 2765
law 2774
subst 2768 2764 2761 2773 2775
+ 2686 1
+ 204 2769
= 2777 2778
+ 1073 5
+ 2780 1
= 2781 2738
all 2782
spec 23 2656 334
spec 2783 2657 2784
spec 2779 51 2785
subst 2760 2765 2762 2776 2786
subst 2760 2762 2752 2763 2787
refl 2756
law 2789
subst 2759 2755 2752 2788 2790
+ 2687 1
+ 204 2777
= 2792 2793
spec 2783 2669 2784
spec 2794 51 2795
subst 2751 2756 2753 2791 2796
subst 2751 2753 2732 2754 2797
refl 2747
law 2799
subst 2750 2746 2732 2798 2800
+ 2688 1
+ 204 2792
= 2802 2803
spec 2783 2670 2784
spec 2804 51 2805
subst 2731 2747 2733 2801 2806
subst 2731 2733 2723 2745 2807
refl 2727
law 2809
subst 2730 2726 2723 2808 2810
+ 2689 1
+ 5 2802
= 2812 2813
spec 23 1 334
spec 22 2671 2815
spec 2814 51 2816
subst 2722 2727 2724 2811 2817
subst 2722 2724 2714 2725 2818
refl 2718
law 2820
subst 2721 2717 2714 2819 2821
+ 2690 1
+ 5 2812
= 2823 2824
spec 22 2672 2815
spec 2825 51 2826
subst 2713 2718 2715 2822 2827
subst 2713 2715 2701 2716 2828
refl 2709
law 2830
subst 2712 2708 2701 2829 2831
+ 2691 1
+ 5 2823
= 2833 2834
spec 22 2673 2815
spec 2835 51 2836
subst 2700 2709 2702 2832 2837
subst 2700 2702 2675 2707 2838
refl 2696
law 2840
subst 2699 2695 2675 2839 2841
+ 2692 1
+ 51 2833
= 2843 2844
spec 1128 2674 1129
spec 2845 51 2846
subst 2694 2696 2676 2842 2847
s 2675
= 1 2693
+ 2675 0
s 2851
+ 2692 0
s 2853
= 2854 181
add0 2675
law 2856
refl 2852
law 2858
subst 2855 2851 2675 2857 2859
addS 2675 0
law 2861
subst 2694 2852 2849 2860 2862
refl 2685
law 2864
subst 2850 2685 2849 2863 2865
= 2682 181
= 2681 1
+ 1 2656
+ 1 2869
+ 51 2870
* 192 2871
+ 5 204
+ 5 2873
+ 51 2874
* 929 2875
= 2876 1
+ 1 2670
+ 2871 2878
+ 5 2687
+ 2875 2880
= 2881 1
+ 2870 2878
+ 51 2883
+ 2874 2880
+ 51 2885
= 2886 192
= 2885 1
+ 2869 2878
+ 1 2889
+ 2873 2880
+ 5 2891
= 2892 8
= 2891 1
+ 2656 2878
+ 1 2895
+ 204 2880
+ 5 2897
= 2898 8
+ 204 8
+ 5 2735
= 2900 2901
spec 2742 1 2743
spec 2902 2670 2903
refl 2896
law 2905
subst 2899 2895 2672 2904 2906
+ 2873 1
= 2908 2901
spec 22 2656 2815
spec 2909 2878 2910
subst 2894 2896 2673 2907 2911
refl 2890
law 2913
subst 2893 2889 2673 2912 2914
+ 2874 1
+ 5 2908
= 2916 2917
spec 22 2869 2815
spec 2918 2878 2919
subst 2888 2890 2674 2915 2920
refl 2884
law 2922
subst 2887 2883 2674 2921 2923
+ 2875 1
+ 51 2916
= 2925 2926
spec 1128 2870 1129
spec 2927 2878 2928
subst 2882 2884 2675 2924 2929
* 51 2871
* 1 2871
+ 2931 2932
* 51 2875
* 5 2875
+ 2934 2935
= 2936 1
+ 2871 2932
+ 2875 2935
= 2939 2925
= 2935 1
* 1 2870
+ 52 2942
* 5 2874
+ 1623 2944
= 2945 1
+ 1 2942
+ 5 2944
= 2948 8
= 2944 1
* 1 2869
+ 2656 2951
* 5 2873
+ 204 2953
= 2954 2735
* 5 8
+ 204 59
= 2956 2957
spec 74 1 334
spec 73 1 2959
spec 2958 2656 2960
refl 2952
law 2962
subst 2955 2951 2669 2961 2963
spec 2958 2869 2960
subst 2950 2952 2670 2964 2965
refl 2947
law 2967
subst 2949 2942 2670 2966 2968
+ 1 2944
= 2945 2970
spec 53 1 334
refl 2943
law 2973
subst 2971 52 1 2972 2974
subst 2946 2947 2878 2969 2975
* 5 192
+ 1623 59
= 2977 2978
spec 73 51 2959
spec 2979 2870 2980
subst 2941 2943 2878 2976 2981
refl 2938
law 2983
subst 2940 2932 2878 2982 2984
+ 1 2935
= 2936 2986
= 2934 1
* 51 2870
+ 1265 2989
* 51 2874
+ 1265 2991
= 2992 1
+ 51 2989
+ 51 2991
= 2995 192
= 2991 1
* 51 2869
+ 55 2998
* 51 2873
+ 1289 3000
= 3001 1
+ 1 2998
+ 5 3000
= 3004 8
= 3000 1
* 51 2656
+ 55 3007
* 51 204
+ 1289 3009
= 3010 1
+ 1 3007
+ 5 3009
= 3013 8
spec 56 2656 334
refl 3012
law 3016
subst 3014 3007 2656 3015 3017
+ 1 3009
= 3010 3019
spec 56 1 334
refl 3008
law 3022
subst 3020 55 1 3021 3023
subst 3011 3012 2869 3018 3024
spec 1292 1 1293
spec 1291 2656 3026
subst 3006 3008 2869 3025 3027
refl 3003
law 3029
subst 3005 2998 2869 3028 3030
+ 1 3000
= 3001 3032
refl 2999
law 3034
subst 3033 55 1 3021 3035
subst 3002 3003 2870 3031 3036
spec 1291 2869 3026
subst 2997 2999 2870 3037 3038
refl 2994
law 3040
subst 2996 2989 2870 3039 3041
+ 1 2991
= 2992 3043
refl 2990
law 3045
subst 3044 1265 51 1280 3046
subst 2993 2994 2871 3042 3047
spec 1287 2870 1294
subst 2988 2990 2871 3048 3049
refl 2933
law 3051
subst 2987 2931 2871 3050 3052
subst 2937 2938 2879 2985 3053
spec 1307 1 1308
spec 1306 2871 3055
subst 2877 2933 2879 3054 3056
subst 2877 2879 2675 2930 3057
* 192 2677
* 929 2680
= 3060 1304
= 2680 1
* 192 192
* 929 929
= 3064 1
+ 192 2869
spec 1127 2869 1754
* 1 192
+ 1285 3068
* 51 929
* 5 929
+ 3070 3071
= 3072 1
+ 192 3068
+ 929 3071
= 3075 1125
= 3071 1
+ 52 2656
+ 1623 204
+ 1 204
= 3079 3080
refl 3078
law 3082
subst 3081 52 1 2972 3083
spec 2979 1 2980
subst 3077 3078 2869 3084 3085
refl 3074
law 3087
subst 3076 3068 2869 3086 3088
+ 1 3071
= 3072 3090
= 3070 1
+ 1265 1289
= 3093 1
+ 51 55
+ 51 1289
= 3096 192
refl 3095
law 3098
subst 3097 55 1 3021 3099
+ 1 1289
= 3093 3101
refl 1286
law 3103
subst 3102 1265 51 1280 3104
subst 3094 3095 192 3100 3105
spec 1287 1 1294
subst 3092 1286 192 3106 3107
refl 3069
law 3109
subst 3091 1285 192 3108 3110
subst 3073 3074 3066 3089 3111
spec 1306 192 3055
subst 3065 3069 3066 3112 3113
subst 3065 3066 2871 3067 3114
* 192 181
* 929 6
= 3117 1304
refl 3116
law 3119
subst 3118 181 192 1009 3120
* 1 6
= 2680 3122
refl 2677
law 3124
subst 3123 181 192 1009 3125
subst 3062 3116 3063 3121 3126
subst 3062 3063 2871 3115 3127
refl 3059
law 3129
subst 3061 2677 2871 3128 3130
* 1 2680
= 2681 3132
refl 2678
law 3134
subst 3133 181 192 1009 3135
subst 2868 3059 2872 3131 3136
subst 2868 2872 2675 3058 3137
refl 2679
law 3139
subst 2867 2678 2675 3138 3140
subst 2684 2849 2685 2866 3141
subst 2684 2685 2676 2848 3142
subst 2683 2679 2676 3143 3140
+ 51 192
+ 51 2869
* 3145 3146
+ 51 929
+ 51 2873
* 3148 3149
= 3150 1
+ 1 2878
+ 51 3152
+ 3146 3153
+ 5 2880
+ 51 3155
+ 3149 3156
= 3157 1
+ 2869 3153
+ 51 3159
+ 2873 3156
+ 51 3161
= 3162 192
= 3161 1
+ 2656 3153
+ 1 3165
+ 204 3156
+ 5 3167
= 3168 8
= 3167 1
+ 2656 3152
+ 51 3171
+ 204 3155
+ 51 3173
= 3174 192
= 3173 1
spec 2902 2878 2903
subst 3176 2896 2673 2907 3177
refl 3172
law 3179
subst 3175 3171 2673 3178 3180
spec 2737 3152 2744
subst 3170 3172 2701 3181 3182
refl 3166
law 3184
subst 3169 3165 2701 3183 3185
spec 2909 3153 2910
subst 3164 3166 2702 3186 3187
subst 3164 2702 2675 2707 3188
refl 3160
law 3190
subst 3163 3159 2675 3189 3191
+ 3149 1
+ 51 2908
= 3193 3194
spec 1128 2869 1129
spec 3195 3153 3196
subst 3158 3160 2676 3192 3197
* 51 3146
* 192 3146
+ 3199 3200
* 51 3149
* 929 3149
+ 3202 3203
= 3204 1
+ 3146 3200
+ 3149 3203
= 3207 3193
= 3203 1
+ 1 2669
+ 3146 3210
+ 5 2686
+ 3149 3212
= 3213 1
+ 2869 3210
+ 51 3215
+ 2873 3212
+ 51 3217
= 3218 192
= 3217 1
+ 2656 3210
+ 1 3221
+ 204 3212
+ 5 3223
= 3224 8
spec 2902 2669 2903
refl 3222
law 3227
subst 3225 3221 2878 3226 3228
spec 2909 3210 2910
subst 3220 3222 3152 3229 3230
refl 3216
law 3232
subst 3219 3215 3152 3231 3233
spec 3195 3210 3196
subst 3214 3216 3153 3234 3235
* 1 3146
+ 3199 3237
* 5 3149
+ 3202 3239
= 3240 1
+ 3146 3237
+ 3149 3239
= 3243 3193
= 3239 1
+ 52 2951
+ 1623 2953
= 3247 1
+ 1 2951
+ 5 2953
= 3250 8
refl 3249
law 3252
subst 3251 2951 2669 2961 3253
+ 1 2953
= 3247 3255
refl 3246
law 3257
subst 3256 52 1 2972 3258
subst 3248 3249 3210 3254 3259
spec 2979 2869 2980
subst 3245 3246 3210 3260 3261
refl 3242
law 3263
subst 3244 3237 3210 3262 3264
+ 1 3239
= 3240 3266
= 3202 1
+ 1265 2998
+ 1265 3000
= 3270 1
+ 51 2998
+ 51 3000
= 3273 192
refl 3272
law 3275
subst 3274 2998 2869 3028 3276
= 3270 3032
refl 3269
law 3279
subst 3278 1265 51 1280 3280
subst 3271 3272 3146 3277 3281
spec 1287 2869 1294
subst 3268 3269 3146 3282 3283
refl 3238
law 3285
subst 3267 3199 3146 3284 3286
subst 3241 3242 3211 3265 3287
spec 1306 3146 3055
subst 3209 3238 3211 3288 3289
subst 3209 3211 3153 3236 3290
refl 3206
law 3292
subst 3208 3200 3153 3291 3293
+ 1 3203
= 3204 3295
refl 3201
law 3297
subst 3296 3199 3146 3284 3298
subst 3205 3206 3154 3294 3299
* 3148 1
+ 55 1304
= 3301 3302
spec 1307 192 1308
spec 3303 3146 3304
subst 3151 3201 3154 3300 3305
subst 3151 3154 2676 3198 3306
* 181 1
s 3308
* 3145 3309
* 3148 2666
= 3311 3301
= 2666 1
+ 2869 51
+ 2873 51
= 3315 1
+ 51 2656
+ 1 3317
spec 2704 2656 2706
+ 2656 51
+ 1 3320
+ 204 51
+ 5 3322
= 3323 8
= 2735 3080
spec 15 2656 334
spec 3325 51 3326
refl 3321
law 3328
subst 3324 3320 3317 3327 3329
spec 2909 51 2910
subst 3316 3321 3318 3330 3331
subst 3316 3318 3146 3319 3332
s 2869
= 1 3315
+ 2869 0
s 3336
+ 2873 0
s 3338
= 3339 181
add0 2869
law 3341
refl 3337
law 3343
subst 3340 3336 2869 3342 3344
addS 2869 0
law 3346
subst 3316 3337 3334 3345 3347
refl 3314
law 3349
subst 3335 3314 3334 3348 3350
= 2666 181
= 2665 1
* 192 1
* 929 5
= 3355 1
+ 55 2656
+ 1289 204
= 3358 3080
refl 3357
law 3360
subst 3359 55 1 3021 3361
spec 1306 1 3055
subst 3356 3357 2869 3362 3363
= 2665 64
refl 3308
law 3366
subst 3365 181 192 1009 3367
subst 3353 3354 2869 3364 3368
refl 3309
law 3370
subst 3352 3308 2869 3369 3371
subst 3313 3334 3314 3351 3372
subst 3313 3314 3146 3333 3373
refl 3310
law 3375
subst 3312 3309 3146 3374 3376
* 1 2666
= 2667 3378
s 181
= 2664 1
+ 192 51
+ 929 51
= 3383 1
+ 51 907
+ 51 867
= 3386 192
refl 3385
law 3388
subst 3387 907 192 992 3389
spec 1127 51 1754
subst 3384 3385 3145 3390 3391
s 192
= 1 3383
+ 192 0
s 3395
+ 929 0
s 3397
= 3398 181
add0 192
law 3400
refl 3396
law 3402
subst 3399 3395 192 3401 3403
addS 192 0
law 3405
subst 3384 3396 3393 3404 3406
refl 3382
law 3408
subst 3394 3382 3393 3407 3409
= 2664 181
refl 3380
law 3412
subst 3411 181 192 1009 3413
subst 3381 3393 3382 3410 3414
subst 3381 3382 3145 3392 3415
* 3380 3309
refl 3417
law 3418
subst 3379 3380 3145 3416 3419
subst 2668 3310 3147 3377 3420
subst 2668 3147 2676 3307 3421
subst 2668 2676 2679 3144 3422
subst 2659 181 5 2663 3423
mp 2652 2653 3424
intro 3425
mp 2649 334 3426
intro 3427
gen 3428
mp 184 2642 3429
intro 3430
dne 3431
intro 3432
gen 3433
mp 212 2640 3434
intro 3435
spec 186 1 334
= 0 1
imp 3438 89
imp 201 3439
spec 177 0 334
spec 3440 1 3441
mp 201 3442 334
subst 763 1 0 334 765
mp 3438 3443 3444
intro 3445
mp 180 3437 3446
intro 3447
gen 3448
mp 203 3436 3449
intro 3450
imp 97 196
spec 163 0 334
spec 3452 1 3453
mp 97 3454 410
gen 3455
mp 197 3451 3456
intro 3457
mp 180 3437 334
= 969 112
imp 3460 89
all 3461
imp 3462 89
spec 3461 1 334
+ 318 5
= 3465 1
= 1 112
+ 127 17
= 1 3468
refl 146
law 3470
subst 3469 146 17 334 3471
refl 17
law 3473
subst 3467 17 146 3472 3474
= 3465 128
+ 51 2166
+ 112 181
+ 127 6
= 1 3479
= 3479 1
+ 112 192
+ 127 929
= 3483 1
+ 51 113
+ 51 872
= 3486 192
spec 2198 1 2199
refl 3485
law 3489
subst 3487 113 2166 3488 3490
+ 127 192
+ 51 128
= 3492 3493
+ 241 8
+ 241 1
+ 5 3496
= 3495 3497
all 3498
spec 34 112 334
spec 3499 51 3500
spec 3494 1 3501
subst 3484 3485 3477 3491 3502
= 3479 128
refl 3478
law 3505
subst 3504 181 192 1009 3506
subst 3481 3482 3477 3503 3507
subst 3480 3478 3477 3508 3506
+ 1996 1
+ 1999 5
= 3511 1
+ 1999 1
= 3513 3493
spec 1128 112 1129
spec 3514 1 3515
subst 3512 3485 3477 3491 3516
= 3465 13
refl 394
law 3519
subst 3518 260 1996 2217 3520
subst 3466 3510 3477 3517 3521
subst 3466 3477 3478 3509 3522
subst 3476 181 5 2663 3523
subst 3466 146 17 3475 3524
mp 395 3464 3525
intro 3526
mp 3463 334 3527
intro 3528
gen 3529
mp 184 3459 3530
intro 3531
dne 3532
mp 398 334 3533
intro 3534
= 112 1
= 112 113
= 1 2172
refl 938
law 3539
subst 3538 938 17 2176 3540
subst 3537 0 1 3444 3541
subst 3536 25 5 334 3542
mp 37 334 3543
intro 3544
dne 3545
mp 398 334 3546
intro 3547
mp 180 3535 3548
intro 3549
dne 3550
mp 398 334 3551
intro 3552
gen 3553
mp 107 334 3554
intro 3555
dne 3556
intro 3557
intro 3558
gen 3559
gen 3560
mp 191 3458 3561
intro 3562
= 181 0
imp 3564 89
= 6 181
imp 3566 89
all 3567
imp 3568 89
imp 3565 3569
imp 186 3570
all 3571
= 0 0
imp 3573 89
= 0 181
imp 3575 89
all 3576
imp 3577 89
imp 3574 3578
ind 186
refl 0
law 3581
mp 3573 334 3582
intro 3583
dne 3584
intro 3585
mp 3579 3580 3586
= 181 181
spec 3567 1 334
refl 181
law 3590
mp 3588 3589 3591
intro 3592
intro 3593
intro 3594
gen 3595
mp 3572 3587 3596
mp 187 3563 3597
intro 3598
= 157 17
imp 3600 89
all 3601
imp 3602 89
spec 169 5 334
spec 980 1 981
spec 404 5 3605
mp 174 3606 334
spec 110 1 334
spec 109 5 3608
subst 2660 5 1 334 2662
mp 763 3609 3610
mp 310 3607 3611
mp 3603 3604 3612
intro 3613
intro 3614
gen 3615
gen 3616
mp 178 3599 3617
intro 3618
nz 1
law 3620
+ 5 181
= 3622 936
+ 1 6
= 3624 997
= 6 0
imp 3625 3626
+ 1 156
= 3628 13
= 156 5
imp 3629 3630
all 3631
spec 46 181 334
spec 3632 0 3633
spec 3627 5 3634
+ 17 6
= 3636 1
= 1 938
refl 936
law 3639
subst 3638 936 5 942 3640
subst 1732 5 936 3641 334
+ 17 929
= 3643 1
+ 17 192
= 3645 1742
+ 5 113
= 2007 3647
all 3648
spec 34 5 334
spec 3649 51 3650
spec 3646 1 3651
subst 3644 1126 1729 1740 3652
= 3636 25
refl 3622
law 3655
subst 3654 181 192 1009 3656
subst 3637 2703 1729 3653 3657
subst 3637 1729 7 1752 3658
subst 3637 7 936 3642 3659
mp 3623 3635 3660
mp 3564 3621 3661
mp 89 334 3662
intro 3663
gen 3664
mp 167 334 3665
intro 3666
dne 3667
intro 3668
gen 3669
mp 170 3619 3670
intro 3671
spec 964 1 334
+ 260 5
= 3674 181
= 1 146
refl 25
law 3677
subst 3676 25 5 334 3678
subst 2660 5 25 3679 2662
= 3674 1
+ 51 42
s 25
s 146
= 1 3684
= 3684 1
+ 42 51
+ 5 112
+ 3688 51
= 3689 1
+ 1 1733
spec 2704 17 2706
+ 1 865
+ 5 895
= 3694 8
refl 3693
law 3696
subst 3695 865 1733 2169 3697
+ 3688 1
= 3699 3647
spec 22 17 2815
spec 3700 51 3701
subst 3690 3693 3691 3698 3702
subst 3690 3691 3682 3692 3703
s 42
= 1 3689
+ 42 0
s 3707
+ 3688 0
s 3709
= 3710 181
add0 42
law 3712
refl 3708
law 3714
subst 3711 3707 42 3713 3715
addS 42 0
law 3717
subst 3690 3708 3705 3716 3718
refl 3687
law 3720
subst 3706 3687 3705 3719 3721
= 3684 181
spec 2167 1 2168
refl 3683
law 3725
subst 3723 25 42 3724 3726
subst 3686 3705 3687 3722 3727
subst 3686 3687 3682 3704 3728
subst 3685 3683 3682 3729 3726
+ 1996 5
= 3731 1
+ 51 146
= 3733 192
refl 1742
law 3735
subst 3734 25 42 3724 3736
= 3510 3485
spec 1128 17 1129
spec 3738 1 3739
subst 3732 1742 3682 3737 3740
= 3674 13
refl 157
law 3743
subst 3742 156 1733 2186 3744
subst 3681 1741 3682 3741 3745
subst 3681 3682 3683 3730 3746
subst 3675 25 5 3680 3747
mp 158 3673 3748
intro 3749
mp 966 334 3750
intro 3751
gen 3752
mp 107 334 3753
intro 3754
dne 3755
intro 3756
gen 3757
gen 3758
mp 164 3672 3759
intro 3760
spec 130 1 334
+ 113 5
= 3763 18
= 873 113
= 872 112
imp 3765 3766
+ 241 17
+ 3768 1
= 3769 8
= 3768 5
imp 3770 3771
all 3772
spec 40 113 334
spec 3773 17 3774
spec 3767 5 3775
+ 872 17
= 3777 1
+ 1 3688
+ 3468 5
= 1 3780
= 3780 1
+ 17 127
+ 3783 5
= 3784 1
+ 5 2166
spec 3649 1 3650
spec 32 112 3787
+ 17 872
= 3789 25
refl 3647
law 3791
subst 3790 113 2166 3488 3792
+ 3783 1
+ 17 128
= 3794 3795
spec 2009 112 2010
spec 3796 1 3797
subst 3785 3647 3786 3793 3798
subst 3785 3786 3779 3788 3799
= 3780 13
spec 2198 5 2199
refl 147
law 3803
subst 3801 146 3688 3802 3804
subst 3782 3699 3779 3800 3805
subst 3781 147 3779 3806 3804
+ 2166 5
+ 5 127
+ 3809 17
= 3810 1
+ 1 146
+ 5 3468
= 3813 8
refl 3812
law 3815
subst 3814 146 3688 3802 3816
+ 3809 1
+ 5 128
= 3818 3819
spec 22 112 2815
spec 3820 5 3821
subst 3811 3812 3779 3817 3822
= 3777 42
refl 3763
law 3825
subst 3824 113 2166 3488 3826
subst 3778 3808 3779 3823 3827
subst 3778 3779 147 3807 3828
subst 3778 147 18 334 3829
mp 3764 3776 3830
mp 114 3762 3831
intro 3832
mp 132 334 3833
intro 3834
gen 3835
mp 150 334 3836
intro 3837
dne 3838
intro 3839
gen 3840
gen 3841
gen 3842
mp 155 3761 3843
intro 3844
* 241 112
+ 3846 1
= 3847 133
imp 3848 89
all 3849
imp 3850 89
* 438 127
+ 3852 1
= 3853 3846
imp 3854 89
all 3855
imp 3856 89
+ 1088 1020
+ 3846 3858
= 3859 133
spec 3855 3858 334
+ 1110 64
+ 3852 3862
= 3863 1208
+ 241 5
= 1 241
+ 438 17
= 1 3867
refl 3865
law 3869
subst 3868 3865 127 334 3870
refl 127
law 3872
subst 3866 127 3865 3871 3873
* 3867 5
+ 1110 3875
+ 3852 3876
* 3867 1
= 3877 3878
= 1 872
refl 113
law 3881
subst 3880 113 17 334 3882
subst 3467 17 113 3883 3474
= 3877 1
* 1 241
+ 1088 2248
+ 3886 3887
+ 64 3888
* 3865 113
* 3867 872
= 1 3891
= 3891 1
+ 5 241
* 3894 2166
+ 17 438
* 3896 3809
= 3897 1
+ 64 1088
+ 3886 2248
+ 3899 3900
+ 1028 1110
* 5 438
* 127 438
+ 3903 3904
+ 3902 3905
= 3906 1
+ 1088 3900
+ 64 3908
+ 1110 3905
+ 1028 3910
+ 1028 1
= 3911 3912
+ 3903 1
+ 1110 3914
+ 3903 1112
= 3915 3916
spec 2253 3886 2254
spec 3917 2248 3918
refl 3909
law 3920
subst 3913 3908 3888 3919 3921
+ 3902 1
+ 1028 1112
= 3923 3924
+ 1086 5
+ 3926 1
+ 1086 8
= 3927 3928
all 3929
spec 23 64 334
spec 3930 1088 3931
spec 3925 3900 3932
subst 3907 3909 3889 3922 3933
* 5 2166
* 241 2166
+ 3935 3936
* 17 3809
* 438 3809
+ 3938 3939
= 3940 1
+ 3899 3936
+ 3902 3939
= 3943 3923
= 3939 1
+ 2085 3846
* 438 5
+ 3947 3852
= 3948 1
+ 3886 3846
+ 3903 3852
= 3951 3914
* 438 1
* 1 438
= 3953 3954
spec 66 241 334
spec 3955 112 3956
refl 3950
law 3958
subst 3952 3846 2248 3957 3959
+ 1 3852
= 3948 3961
spec 3955 1 3956
refl 3946
law 3964
subst 3962 2085 3886 3963 3965
subst 3949 3950 3900 3960 3966
* 438 8
+ 3947 3953
= 3968 3969
* 520 8
* 520 5
+ 3972 2397
= 3971 3973
all 3974
spec 74 241 334
spec 3975 1 3976
spec 3970 112 3977
subst 3945 3946 3900 3967 3978
refl 3942
law 3980
subst 3944 3936 3900 3979 3981
+ 1 3939
= 3940 3983
= 3938 1
+ 59 1088
+ 69 1110
= 3987 2025
refl 3986
law 3989
subst 3988 59 64 1179 3990
spec 1660 1 1661
spec 72 112 3992
subst 3985 3986 3899 3991 3993
refl 3937
law 3995
subst 3984 3935 3899 3994 3996
subst 3941 3942 3901 3982 3997
* 3896 1
+ 70 3953
= 3999 4000
* 146 1
+ 291 59
= 4002 4003
all 4004
spec 80 5 334
spec 4005 241 4006
spec 4001 2166 4007
subst 3898 3937 3901 3998 4008
subst 3898 3901 3889 3934 4009
* 3894 113
* 3896 872
= 4012 3999
refl 4011
law 4014
subst 4013 113 2166 3488 4015
* 1 872
= 3891 4017
+ 438 1
+ 1 438
= 4019 4020
spec 15 241 334
spec 4021 5 4022
refl 3890
law 4024
subst 4018 3865 3894 4023 4025
subst 3893 4011 3895 4016 4026
subst 3893 3895 3889 4010 4027
subst 3892 3890 3889 4028 4025
+ 3886 1088
+ 64 4030
+ 2248 4031
+ 3903 1110
+ 1028 4033
+ 3904 4034
= 4035 1
+ 2248 4030
+ 64 4037
+ 3904 4033
+ 1028 4039
= 4040 3912
= 4039 1
+ 2248 1088
+ 3886 4043
+ 3904 1110
+ 3903 4045
= 4046 3914
+ 3904 1
+ 1 3904
= 4048 4049
spec 15 2248 334
spec 4050 1088 4051
refl 4044
law 4053
subst 4047 4043 3887 4052 4054
+ 3904 3914
+ 3903 4048
= 4056 4057
* 241 520
+ 4059 8
+ 4059 1
+ 5 4061
= 4060 4062
all 4063
spec 34 2248 334
spec 4064 3886 4065
spec 4058 1088 4066
subst 4042 4044 3888 4055 4067
refl 4038
law 4069
subst 4041 4037 3888 4068 4070
+ 3904 3912
+ 1028 4048
= 4072 4073
spec 4064 64 4065
spec 4074 4030 4075
subst 4036 4038 3889 4071 4076
* 3865 1
+ 1088 4078
+ 2248 4079
+ 3904 3876
= 4081 4048
= 3876 1
+ 64 3886
+ 1088 4084
+ 1028 3903
+ 1110 4086
= 4087 1
+ 1088 3886
+ 64 4089
+ 1110 3903
+ 1028 4091
= 4092 3912
spec 2026 3886 2027
refl 4090
law 4095
subst 4093 4089 4030 4094 4096
+ 1110 3912
= 4098 3924
spec 2253 64 2254
spec 4099 3886 4100
subst 4088 4090 4031 4097 4101
= 3876 1112
= 3875 1
* 3894 1
* 3896 5
= 4106 1
+ 59 2085
+ 69 3947
= 4109 1
+ 64 2085
+ 1028 3947
= 4112 3912
refl 4111
law 4114
subst 4113 2085 3886 3963 4115
+ 1 3947
= 4109 4117
refl 4108
law 4119
subst 4118 59 64 1179 4120
subst 4110 4111 4084 4116 4121
spec 4001 1 4007
subst 4107 4108 4084 4122 4123
= 3875 64
refl 4078
law 4126
subst 4125 3865 3894 4023 4127
subst 4104 4105 4084 4124 4128
refl 4079
law 4130
subst 4103 4078 4084 4129 4131
subst 4083 4085 4031 4102 4132
refl 4080
law 4134
subst 4082 4079 4031 4133 4135
+ 1 3876
= 3877 4137
+ 3846 4079
refl 4139
law 4140
subst 4138 3846 2248 3957 4141
subst 3885 4080 4032 4136 4142
subst 3885 4032 3889 4077 4143
subst 3885 3889 3890 4029 4144
subst 3879 113 17 3884 4145
subst 3864 3865 127 3874 4146
mp 3860 3861 4147
intro 4148
mp 3857 334 4149
intro 4150
gen 4151
mp 116 334 4152
intro 4153
dne 4154
mp 3851 334 4155
intro 4156
gen 4157
mp 131 334 4158
intro 4159
dne 4160
intro 4161
intro 4162
gen 4163
gen 4164
gen 4165
gen 4166
mp 145 3845 4167
intro 4168
= 3496 112
imp 4170 89
all 4171
imp 4172 89
+ 127 8
= 4174 17
spec 4171 8 334
+ 241 18
= 4177 1
= 4177 13
= 1 3768
refl 872
law 4181
subst 4180 872 112 334 4182
refl 112
law 4184
subst 689 112 872 4183 4185
+ 1 3809
+ 3768 5
= 1 4188
= 4188 1
+ 17 241
+ 4191 5
= 4192 1
+ 5 2197
spec 32 127 3787
+ 17 3865
= 4196 25
+ 1 241
= 3496 4198
spec 15 127 334
spec 4199 1 4200
refl 3819
law 4202
subst 4197 128 2197 4201 4203
+ 4191 1
+ 17 3496
= 4205 4206
spec 2009 127 2010
spec 4207 1 4208
subst 4193 3819 4194 4204 4209
subst 4193 4194 4187 4195 4210
= 4188 13
spec 4199 5 4200
refl 873
law 4214
subst 4212 872 3809 4213 4215
subst 4190 3818 4187 4211 4216
subst 4189 873 4187 4217 4215
+ 127 13
+ 5 17
+ 241 4220
= 4221 1
+ 1 872
+ 5 3768
= 4224 8
refl 4223
law 4226
subst 4225 872 3809 4213 4227
+ 438 8
+ 5 4019
= 4229 4230
all 4231
spec 34 127 334
spec 4232 1 4233
spec 3498 5 4234
subst 4222 4223 4187 4228 4235
= 4177 3496
refl 4174
law 4238
subst 4237 8 13 1600 4239
subst 4178 4219 4187 4236 4240
subst 4178 4187 873 4218 4241
subst 4179 872 112 4186 4242
subst 4178 113 17 3884 4243
mp 4175 4176 4244
intro 4245
mp 4173 334 4246
intro 4247
gen 4248
mp 116 334 4249
intro 4250
dne 4251
mp 881 334 4252
intro 4253
gen 4254
mp 116 334 4255
intro 4256
dne 4257
intro 4258
intro 4259
gen 4260
gen 4261
gen 4262
mp 126 4169 4263
intro 4264
= 936 1
spec 106 0 334
= 938 1
subst 4268 5 1 334 942
mp 4266 4267 4269
intro 4270
intro 4271
gen 4272
gen 4273
mp 111 4265 4274
intro 4275
= 907 181
spec 100 51 334
= 1 6
subst 4279 181 192 1009 3591
subst 996 192 181 4280 992
mp 4277 4278 4281
intro 4282
gen 4283
mp 103 4276 4284
intro 4285
spec 95 1 334
spec 3 1 334
mp 3 4287 4288
intro 4289
gen 4290
mp 98 4286 4291
intro 4292
= 997 1
spec 90 0 334
mp 4294 4295 1001
intro 4296
gen 4297
mp 93 4293 4298
intro 4299
* 69 181
* 5 181
* 17 4302
= 4301 4303
imp 84 4304
all 4305
* 59 0
* 1 0
* 5 4308
= 4307 4309
ind 84
* 69 0
= 4312 1
* 5 0
* 17 0
= 4315 70
= 1 4314
mul0 1
law 4318
refl 4308
law 4320
subst 4317 4308 0 4319 4321
refl 4314
law 4323
subst 4316 0 4308 4322 4324
= 1 4315
mul0 5
law 4327
subst 4326 4314 0 4328 4324
subst 3438 4314 4309 4325 4329
mul0 59
law 4331
subst 4313 0 4309 4330 4332
mp 4310 4311 4333
* 225 6
= 4335 1
+ 82 69
* 225 5
+ 4338 225
= 4339 1
+ 83 69
+ 2507 225
= 4342 1
+ 59 5
* 17 4344
+ 69 17
* 112 4346
= 4347 291
* 17 6
= 1 4349
mulS 5 1
law 4351
refl 4302
law 4353
subst 4350 4302 4344 4352 4354
refl 4345
law 4356
subst 4348 4344 4302 4355 4357
= 1 4347
+ 69 1
* 112 4360
+ 2507 291
= 4361 4362
spec 1558 59 1559
spec 4363 5 4364
subst 4359 4345 4341 4365 4357
subst 4343 4345 4303 4358 4366
= 4339 1503
refl 4337
law 4369
subst 4368 82 83 334 4370
subst 4340 4341 4303 4367 4371
mulS 69 1
law 4373
subst 4336 4337 4303 4372 4374
intro 4375
gen 4376
mp 4306 4334 4377
gen 4378
gen 4379
mp 87 4300 4380
intro 4381
+ 112 17
* 4383 5
= 4384 1
* 1 18
* 5 4383
= 4387 1
+ 1034 64
+ 1088 1028
= 4390 1
+ 70 64
+ 135 1028
+ 135 1
= 4393 4394
spec 66 1 334
spec 65 5 4396
refl 4392
law 4398
subst 4395 64 59 4397 4399
+ 1 1028
= 4390 4401
spec 65 17 4396
refl 4389
law 4404
subst 4402 1034 70 4403 4405
subst 4391 4392 77 4400 4406
* 5 113
+ 1088 59
= 4408 4409
spec 73 17 2959
spec 4410 5 4411
subst 4388 4389 77 4407 4412
* 4383 1
* 1 4383
= 4414 4415
spec 66 18 334
spec 4416 1 4417
subst 4385 4386 77 4413 4418
gen 4419
gen 4420
gen 4421
mp 81 4382 4422
intro 4423
* 17 3622
* 17 181
+ 69 4426
= 4425 4427
imp 72 4428
all 4429
* 5 997
+ 59 4314
= 4431 4432
ind 72
* 17 936
= 4435 1
= 69 1
+ 59 0
+ 69 0
= 4439 4360
refl 4438
law 4441
subst 4440 0 4314 4329 4442
= 1 4439
add0 59
law 4445
subst 4444 4438 59 4446 4442
subst 4437 4438 4432 4443 4447
= 4435 70
refl 4431
law 4450
subst 4449 997 1 1001 4451
subst 4436 59 4432 4448 4452
mp 4433 4434 4453
* 112 3636
= 4455 1
* 17 9
s 18
* 112 4458
= 4459 1
+ 68 17
* 112 18
+ 4462 112
= 4463 1
+ 71 17
+ 225 135
+ 4466 112
= 4467 1
+ 70 17
+ 69 4469
+ 135 112
+ 225 4471
+ 225 1
= 4472 4473
* 112 6
= 1 4475
mulS 17 1
law 4477
refl 4426
law 4479
subst 4476 4426 4469 4478 4480
refl 4470
law 4482
subst 4474 4469 4426 4481 4483
+ 4466 1
+ 225 4394
= 4485 4486
+ 2039 5
+ 4488 1
+ 2039 8
= 4489 4490
all 4491
spec 23 69 334
spec 4492 70 4493
spec 4487 17 4494
subst 4468 4470 4427 4484 4495
= 4463 2166
refl 4461
law 4498
subst 4497 68 71 334 4499
subst 4464 4465 4427 4496 4500
mulS 17 8
law 4502
subst 4460 4461 4427 4501 4503
= 4455 291
addS 5 1
law 4506
refl 4425
law 4508
subst 4505 3622 9 4507 4509
subst 4456 4457 4427 4504 4510
intro 4511
gen 4512
mp 4430 4454 4513
gen 4514
gen 4515
mp 75 4424 4516
intro 4517
* 181 5
= 4302 4519
imp 65 4520
all 4521
= 4308 48
ind 65
= 4314 1
* 0 5
= 1 4526
spec 49 1 334
refl 48
law 4529
subst 4527 48 0 4528 4530
subst 4525 0 48 4531 4319
mp 4523 4524 4532
= 4349 1
= 4346 1
+ 64 5
* 6 17
= 1 4537
spec 62 1 334
spec 61 5 4539
refl 4519
law 4541
subst 4538 4519 4536 4540 4542
= 4346 42
refl 4344
law 4545
subst 4544 59 64 334 4546
subst 4535 4536 4519 4543 4547
subst 4534 4344 4519 4548 4352
intro 4549
gen 4550
mp 4522 4533 4551
gen 4552
mp 67 4518 4553
intro 4554
* 6 181
+ 4302 181
= 4556 4557
imp 61 4558
all 4559
* 181 0
+ 4308 0
= 4561 4562
ind 61
* 6 0
= 4565 1
+ 4314 0
= 1 4567
add0 4308
law 4569
refl 4562
law 4571
subst 4568 4562 4308 4570 4572
subst 3438 4308 4562 4573 4322
mul0 181
law 4575
subst 4566 0 4562 4574 4576
mp 4563 4564 4577
* 156 6
= 4579 1
+ 58 6
+ 1983 156
= 4582 1
+ 60 6
+ 69 5
+ 4585 156
= 4586 1
+ 60 5
s 4588
+ 4585 17
s 4590
= 4591 1
+ 4344 1
s 4593
+ 4346 5
s 4595
= 4596 1
+ 4344 181
+ 4346 6
= 4599 3624
refl 4598
law 4601
subst 4600 4344 4302 4355 4602
= 1 4599
addS 4344 1
law 4605
subst 4604 4598 4594 4606 4602
subst 4597 4598 4557 4603 4607
= 4591 181
+ 4585 1
+ 4360 5
= 4610 4611
+ 225 5
+ 4613 1
+ 4473 5
= 4614 4615
all 4616
spec 29 59 334
spec 4617 1 4618
spec 4612 5 4619
refl 4589
law 4621
subst 4609 4588 4593 4620 4622
subst 4592 4594 4557 4608 4623
addS 60 5
law 4625
subst 4587 4589 4557 4624 4626
= 4582 3628
refl 4581
law 4629
subst 4628 58 60 334 4630
subst 4583 4584 4557 4627 4631
mulS 6 1
law 4633
subst 4580 4581 4557 4632 4634
intro 4635
gen 4636
mp 4560 4578 4637
gen 4638
mp 63 4555 4639
intro 4640
* 51 181
= 4642 181
imp 56 4643
all 4644
* 51 0
= 4646 0
ind 56
mul0 51
law 4649
mp 4647 4648 4650
* 51 6
= 4652 1
+ 55 51
+ 1289 51
= 4655 1
+ 55 0
s 4657
+ 1289 0
s 4659
= 4660 1
s 55
s 1289
= 4663 181
refl 4662
law 4665
subst 4664 55 1 334 4666
= 4660 181
add0 55
law 4669
refl 4658
law 4671
subst 4668 4657 55 4670 4672
subst 4661 4662 181 4667 4673
addS 55 0
law 4675
subst 4656 4658 181 4674 4676
mulS 51 1
law 4678
subst 4653 4654 181 4677 4679
intro 4680
gen 4681
mp 4645 4651 4682
mp 57 4641 4683
intro 4684
= 1623 1
+ 4308 1
+ 4314 5
= 4688 1
= 4688 13
refl 4687
law 4691
subst 4690 4308 0 4319 4692
subst 4689 2 1 4288 4693
mulS 1 0
law 4695
subst 4686 4687 1 4694 4696
gen 4697
mp 54 4685 4698
intro 4699
* 0 181
= 4701 0
imp 49 4702
all 4703
* 0 0
= 4705 0
ind 49
mul0 0
law 4708
mp 4706 4707 4709
* 0 6
= 4711 1
+ 48 0
+ 4526 0
= 4714 1
add0 48
law 4716
subst 4715 48 0 334 4717
mulS 0 1
law 4719
subst 4712 4713 0 4718 4720
intro 4721
gen 4722
mp 4704 4710 4723
mp 50 4700 4724
intro 4725
= 113 25
= 112 17
imp 4727 4728
= 128 8
= 127 5
imp 4730 4731
all 4732
spec 40 17 334
spec 4733 5 4734
spec 4729 1 4735
= 146 1
= 3688 1
spec 14 5 991
subst 4738 13 8 4739 334
subst 4737 42 8 4740 3724
mp 36 4736 4741
intro 4742
gen 4743
gen 4744
gen 4745
mp 47 4726 4746
intro 4747
+ 17 181
= 4749 3622
imp 4750 37
imp 38 4751
all 4752
= 936 997
imp 4754 104
ind 38
= 17 1
subst 4268 997 1 1001 334
subst 4757 936 1 4758 3641
intro 4759
mp 4755 4756 4760
= 3683 9
inj 25 8
law 4763
+ 112 6
= 4765 1
subst 4766 3622 9 4507 334
= 1 4765
addS 17 1
law 4769
refl 4749
law 4771
subst 4768 4749 3683 4770 4772
subst 3686 4749 9 4767 4773
mp 4762 4764 4774
mp 36 334 4775
intro 4776
intro 4777
gen 4778
mp 4753 4761 4779
gen 4780
gen 4781
mp 41 4748 4782
intro 4783
+ 112 18
= 4785 1
+ 4383 5
= 4787 1
+ 4220 1
+ 17 112
+ 4790 1
+ 17 113
= 4791 4792
spec 2009 17 2010
spec 4793 1 4794
= 4787 13
spec 2167 5 2168
refl 19
law 4798
subst 4796 18 4220 4797 4799
subst 4788 4789 31 4795 4800
= 1 4787
+ 4383 1
+ 112 25
= 4803 4804
= 873 4174
all 4806
spec 23 17 334
spec 4807 5 4808
spec 4805 1 4809
subst 4802 19 20 4810 4799
subst 4786 19 31 4801 4811
gen 4812
gen 4813
gen 4814
mp 35 4784 4815
intro 4816
+ 17 13
+ 146 17
= 1 4819
spec 4807 1 4808
spec 2008 5 4821
refl 26
law 4823
subst 4820 26 4818 4822 4824
= 4785 113
refl 20
law 4827
subst 4826 8 13 1600 4828
subst 4786 4818 26 4825 4829
subst 4788 20 26 4830 4810
gen 4831
gen 4832
gen 4833
mp 30 4817 4834
intro 4835
+ 18 181
+ 17 3622
= 4837 4838
imp 21 4839
all 4840
+ 8 0
+ 5 997
= 4842 4843
ind 21
+ 18 0
= 4846 1
= 18 25
= 1 936
refl 997
law 4850
subst 4849 997 1 1001 4851
refl 8
law 4853
subst 4848 1 997 4852 4854
add0 8
law 4856
subst 4847 8 4843 4855 4857
mp 4844 4845 4858
+ 4383 6
= 4860 1
s 19
s 4787
= 4863 1
s 20
s 4785
= 4866 1
+ 17 9
+ 112 4458
= 4869 113
= 1 3636
subst 4871 3622 9 4507 3656
refl 4868
law 4873
subst 4870 9 3622 4872 4874
= 1 4869
addS 17 8
law 4877
subst 4876 4868 4865 4878 4874
subst 4867 4868 4838 4875 4879
= 4863 181
refl 4862
law 4882
subst 4881 19 20 334 4883
subst 4864 4865 4838 4880 4884
addS 18 1
law 4886
subst 4861 4862 4838 4885 4887
intro 4888
gen 4889
mp 4841 4859 4890
gen 4891
gen 4892
mp 24 4836 4893
intro 4894
= 3622 1724
imp 14 4896
all 4897
= 997 2
ind 14
+ 0 5
= 1 4901
refl 2
law 4903
subst 4902 2 1 4288 4904
subst 4266 1 2 4905 1001
mp 4899 4900 4906
= 4458 1
s 13
= 1 1727
spec 11 1 334
spec 10 5 4911
subst 4910 1724 4909 4912 1758
= 4458 181
refl 9
law 4915
subst 4914 8 13 334 4916
subst 4908 4909 1724 4913 4917
subst 3637 9 1724 4918 4507
intro 4919
gen 4920
mp 4898 4907 4921
gen 4922
mp 16 4895 4923
intro 4924
+ 6 181
s 3622
= 4926 4927
imp 10 4928
all 4929
+ 181 0
= 4931 998
ind 10
+ 6 0
= 4934 1
subst 3566 1 997 4852 3591
add0 181
law 4937
subst 4935 181 998 4936 4938
mp 4932 4933 4939
+ 156 6
= 4941 1
s 7
s 1730
= 4944 1
s 9
s 4458
= 4947 181
refl 4946
law 4949
subst 4948 9 3622 4872 4950
= 4944 181
refl 4943
law 4953
subst 4952 7 9 334 4954
subst 4945 4946 4927 4951 4955
addS 6 1
law 4957
subst 4942 4943 4927 4956 4958
intro 4959
gen 4960
mp 4930 4940 4961
gen 4962
mp 12 4925 4963
intro 4964
+ 0 181
= 4966 181
imp 3 4967
all 4968
+ 0 0
= 4970 0
ind 3
add0 0
law 4973
mp 4971 4972 4974
+ 0 6
= 4976 1
s 2
s 4901
= 4979 181
refl 4978
law 4981
subst 4980 2 1 334 4982
addS 0 1
law 4984
subst 4977 4978 181 4983 4985
intro 4986
gen 4987
mp 4969 4975 4988
mp 4 4965 4989"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False)))) → ((∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((Nat.succ n3) * n0)) * n4) = (Nat.succ ((Nat.succ ((Nat.succ n1) * n0)) * n2))) → False)) → False))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((n2 + n3) = n1)) → (∃ n3 : Nat, ((n2 * n3) = n0))))) → (∃ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → (∃ n4 : Nat, (((Nat.succ ((Nat.succ n3) * n0)) * n4) = (Nat.succ ((Nat.succ ((Nat.succ n1) * n0)) * n2))))))))))) :=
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
