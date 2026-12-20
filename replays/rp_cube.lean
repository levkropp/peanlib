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
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
* 10 2
* 4 4
* 4 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
imp 9 18
all 19"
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
= 5 1
= 25 5
bot
imp 83 84
all 85
imp 86 84
imp 82 87
all 88
all 89
v n3
+ 91 1
= 92 17
imp 93 84
all 94
imp 95 84
= 92 5
imp 97 84
all 98
imp 99 84
imp 87 100
imp 96 101
all 102
all 103
all 104
= 7 5
imp 106 84
all 107
imp 108 84
imp 109 84
all 110
s 17
+ 112 1
= 113 5
imp 114 84
all 115
imp 116 84
imp 82 84
imp 117 118
all 119
all 120
= 1 0
imp 122 84
s 1
= 5 124
imp 125 84
all 126
imp 127 84
imp 123 128
all 129
+ 51 1
= 131 5
imp 132 84
all 133
imp 134 84
imp 135 128
all 136
hyp
spec 136 1 138
mp 135 139 138
* 112 1
* 17 17
* 17 142
s 143
= 141 144
imp 145 84
all 146
imp 147 84
s 59
* 6 149
* 5 5
* 5 151
s 152
= 150 153
spec 146 149 138
s 64
* 124 156
* 1 1
* 1 158
s 159
= 157 160
= 1 17
refl 5
law 163
subst 162 5 124 138 164
s 6
* 6 5
s 167
* 166 168
= 169 1
+ 158 159
+ 158 171
+ 158 172
+ 1 173
+ 1 174
+ 1 175
+ 51 176
+ 51 177
* 124 124
* 124 179
s 180
* 6 6
* 6 182
s 183
= 1 184
= 184 1
+ 177 51
+ 151 152
+ 151 188
+ 151 189
+ 5 190
+ 5 191
+ 5 192
+ 51 193
+ 194 51
= 195 1
+ 176 51
+ 51 197
+ 193 51
+ 51 199
= 200 131
= 199 1
+ 51 175
+ 1 203
+ 5 131
+ 51 8
= 205 206
spec 34 1 138
spec 33 51 208
spec 207 175 209
+ 175 51
+ 1 211
+ 192 51
+ 5 213
= 214 8
= 213 1
+ 51 174
+ 1 217
spec 207 174 209
+ 174 51
+ 1 220
+ 191 51
+ 5 222
= 223 8
= 222 1
+ 51 173
+ 1 226
spec 207 173 209
+ 173 51
+ 1 229
+ 190 51
+ 5 231
= 232 8
= 231 1
+ 51 172
+ 158 235
+ 151 131
+ 151 1
+ 51 238
= 237 239
+ 142 8
+ 142 1
+ 5 242
= 241 243
all 244
spec 34 158 138
spec 245 51 246
spec 240 172 247
+ 172 51
+ 158 249
+ 189 51
+ 151 251
= 252 238
= 251 1
+ 51 171
+ 158 255
spec 240 171 247
+ 171 51
+ 158 258
+ 188 51
+ 151 260
= 261 238
= 260 1
+ 51 159
+ 158 264
spec 240 159 247
+ 159 51
+ 158 267
+ 152 51
+ 151 269
= 270 238
+ 152 1
+ 1 152
= 272 273
spec 15 159 138
spec 274 51 275
refl 268
law 277
subst 271 267 264 276 278
+ 188 1
+ 151 272
= 280 281
+ 142 5
+ 283 1
= 284 241
all 285
spec 23 158 138
spec 286 159 287
spec 282 51 288
subst 263 268 265 279 289
subst 263 265 255 266 290
refl 259
law 292
subst 262 258 255 291 293
+ 189 1
+ 151 280
= 295 296
spec 286 171 287
spec 297 51 298
subst 254 259 256 294 299
subst 254 256 235 257 300
refl 250
law 302
subst 253 249 235 301 303
+ 190 1
+ 151 295
= 305 306
spec 286 172 287
spec 307 51 308
subst 234 250 236 304 309
subst 234 236 226 248 310
refl 230
law 312
subst 233 229 226 311 313
+ 191 1
+ 5 305
= 315 316
spec 23 1 138
spec 22 173 318
spec 317 51 319
subst 225 230 227 314 320
subst 225 227 217 228 321
refl 221
law 323
subst 224 220 217 322 324
+ 192 1
+ 5 315
= 326 327
spec 22 174 318
spec 328 51 329
subst 216 221 218 325 330
subst 216 218 203 219 331
refl 212
law 333
subst 215 211 203 332 334
+ 193 1
+ 5 326
= 336 337
spec 22 175 318
spec 338 51 339
subst 202 212 204 335 340
subst 202 204 177 210 341
refl 198
law 343
subst 201 197 177 342 344
+ 194 1
+ 51 336
= 346 347
+ 51 5
+ 349 1
= 350 206
all 351
spec 23 51 138
spec 352 176 353
spec 348 51 354
subst 196 198 178 345 355
s 177
= 1 195
+ 177 0
s 359
+ 194 0
s 361
= 362 124
add0 177
law 364
refl 360
law 366
subst 363 359 177 365 367
addS 177 0
law 369
subst 196 360 357 368 370
refl 187
law 372
subst 358 187 357 371 373
= 184 124
= 183 1
+ 1 158
+ 1 377
+ 51 378
* 131 379
+ 5 151
+ 5 381
+ 51 382
* 349 383
= 384 1
+ 1 172
+ 379 386
+ 5 189
+ 383 388
= 389 1
+ 378 386
+ 51 391
+ 382 388
+ 51 393
= 394 131
= 393 1
+ 377 386
+ 1 397
+ 381 388
+ 5 399
= 400 8
= 399 1
+ 158 386
+ 1 403
+ 151 388
+ 5 405
= 406 8
+ 151 8
+ 5 238
= 408 409
spec 245 1 246
spec 410 172 411
refl 404
law 413
subst 407 403 174 412 414
+ 381 1
= 416 409
spec 22 158 318
spec 417 386 418
subst 402 404 175 415 419
refl 398
law 421
subst 401 397 175 420 422
+ 382 1
+ 5 416
= 424 425
spec 22 377 318
spec 426 386 427
subst 396 398 176 423 428
refl 392
law 430
subst 395 391 176 429 431
+ 383 1
+ 51 424
= 433 434
spec 352 378 353
spec 435 386 436
subst 390 392 177 432 437
* 51 379
* 1 379
+ 439 440
* 51 383
* 5 383
+ 442 443
= 444 1
+ 379 440
+ 383 443
= 447 433
= 443 1
* 1 378
+ 52 450
* 5 51
* 5 382
+ 452 453
= 454 1
+ 1 450
+ 5 453
= 457 8
= 453 1
* 1 377
+ 158 460
* 5 381
+ 151 462
= 463 238
* 5 8
+ 151 59
= 465 466
spec 74 1 138
spec 73 1 468
spec 467 158 469
refl 461
law 471
subst 464 460 171 470 472
spec 467 377 469
subst 459 461 172 473 474
refl 456
law 476
subst 458 450 172 475 477
+ 1 453
= 454 479
spec 53 1 138
refl 451
law 482
subst 480 52 1 481 483
subst 455 456 386 478 484
* 5 131
+ 452 59
= 486 487
spec 73 51 468
spec 488 378 489
subst 449 451 386 485 490
refl 446
law 492
subst 448 440 386 491 493
+ 1 443
= 444 495
= 442 1
* 51 51
* 51 378
+ 498 499
* 51 382
+ 498 501
= 502 1
+ 51 499
+ 51 501
= 505 131
= 501 1
* 51 377
+ 55 508
* 51 5
* 51 381
+ 510 511
= 512 1
+ 1 508
+ 5 511
= 515 8
= 511 1
* 51 158
+ 55 518
* 51 151
+ 510 520
= 521 1
+ 1 518
+ 5 520
= 524 8
spec 56 158 138
refl 523
law 527
subst 525 518 158 526 528
+ 1 520
= 521 530
spec 56 1 138
refl 519
law 533
subst 531 55 1 532 534
subst 522 523 377 529 535
* 51 8
+ 510 55
= 537 538
all 539
spec 74 51 138
spec 540 1 541
spec 539 158 542
subst 517 519 377 536 543
refl 514
law 545
subst 516 508 377 544 546
+ 1 511
= 512 548
refl 509
law 550
subst 549 55 1 532 551
subst 513 514 378 547 552
spec 539 377 542
subst 507 509 378 553 554
refl 504
law 556
subst 506 499 378 555 557
+ 1 501
= 502 559
spec 56 51 138
refl 500
law 562
subst 560 498 51 561 563
subst 503 504 379 558 564
* 51 131
+ 498 55
= 566 567
spec 540 51 541
spec 568 378 569
subst 497 500 379 565 570
refl 441
law 572
subst 496 439 379 571 573
subst 445 446 387 494 574
* 349 1
+ 55 59
= 576 577
all 578
spec 80 51 138
spec 579 1 580
spec 578 379 581
subst 385 441 387 575 582
subst 385 387 177 438 583
* 131 179
* 349 182
= 586 576
= 182 1
* 131 131
* 349 349
= 590 1
+ 131 377
spec 352 1 353
spec 351 377 593
* 1 131
+ 566 595
* 51 349
* 5 349
+ 597 598
= 599 1
+ 131 595
+ 349 598
= 602 350
= 598 1
+ 52 158
+ 452 151
+ 1 151
= 606 607
refl 605
law 609
subst 608 52 1 481 610
spec 488 1 489
subst 604 605 377 611 612
refl 601
law 614
subst 603 595 377 613 615
+ 1 598
= 599 617
= 597 1
+ 498 510
= 620 1
+ 51 55
+ 51 510
= 623 131
refl 622
law 625
subst 624 55 1 532 626
+ 1 510
= 620 628
refl 567
law 630
subst 629 498 51 561 631
subst 621 622 131 627 632
spec 568 1 569
subst 619 567 131 633 634
refl 596
law 636
subst 618 566 131 635 637
subst 600 601 592 616 638
spec 578 131 581
subst 591 596 592 639 640
subst 591 592 379 594 641
* 131 124
* 349 6
= 644 576
= 6 1
+ 1 51
spec 15 1 138
spec 14 51 648
+ 5 51
= 1 650
= 650 1
+ 1 0
s 653
+ 5 0
s 655
= 656 124
add0 1
law 658
refl 654
law 660
subst 657 653 1 659 661
addS 1 0
law 663
subst 652 654 124 662 664
refl 647
law 666
subst 651 647 124 665 667
subst 646 647 131 649 668
refl 643
law 670
subst 645 124 131 669 671
* 1 6
= 182 673
refl 179
law 675
subst 674 124 131 669 676
subst 588 643 589 672 677
subst 588 589 379 642 678
refl 585
law 680
subst 587 179 379 679 681
* 1 182
= 183 683
refl 180
law 685
subst 684 124 131 669 686
subst 376 585 380 682 687
subst 376 380 177 584 688
refl 181
law 690
subst 375 180 177 689 691
subst 186 357 187 374 692
subst 186 187 178 356 693
subst 185 181 178 694 691
+ 51 131
+ 51 377
* 696 697
+ 51 349
+ 51 381
* 699 700
= 701 1
+ 1 386
+ 51 703
+ 697 704
+ 5 388
+ 51 706
+ 700 707
= 708 1
+ 377 704
+ 51 710
+ 381 707
+ 51 712
= 713 131
= 712 1
+ 158 704
+ 1 716
+ 151 707
+ 5 718
= 719 8
= 718 1
+ 158 703
+ 51 722
+ 151 706
+ 51 724
= 725 131
= 724 1
spec 410 386 411
subst 727 404 175 415 728
refl 723
law 730
subst 726 722 175 729 731
spec 240 703 247
subst 721 723 203 732 733
refl 717
law 735
subst 720 716 203 734 736
spec 417 704 418
subst 715 717 204 737 738
subst 715 204 177 210 739
refl 711
law 741
subst 714 710 177 740 742
+ 700 1
+ 51 416
= 744 745
spec 352 377 353
spec 746 704 747
subst 709 711 178 743 748
* 51 697
* 131 697
+ 750 751
* 51 700
* 349 700
+ 753 754
= 755 1
+ 697 751
+ 700 754
= 758 744
= 754 1
+ 1 171
+ 697 761
+ 5 188
+ 700 763
= 764 1
+ 377 761
+ 51 766
+ 381 763
+ 51 768
= 769 131
= 768 1
+ 158 761
+ 1 772
+ 151 763
+ 5 774
= 775 8
spec 410 171 411
refl 773
law 778
subst 776 772 386 777 779
spec 417 761 418
subst 771 773 703 780 781
refl 767
law 783
subst 770 766 703 782 784
spec 746 761 747
subst 765 767 704 785 786
* 1 697
+ 750 788
* 5 700
+ 753 790
= 791 1
+ 697 788
+ 700 790
= 794 744
= 790 1
+ 52 460
+ 452 462
= 798 1
+ 1 460
+ 5 462
= 801 8
refl 800
law 803
subst 802 460 171 470 804
+ 1 462
= 798 806
refl 797
law 808
subst 807 52 1 481 809
subst 799 800 761 805 810
spec 488 377 489
subst 796 797 761 811 812
refl 793
law 814
subst 795 788 761 813 815
+ 1 790
= 791 817
= 753 1
+ 498 508
+ 498 511
= 821 1
+ 51 508
+ 51 511
= 824 131
refl 823
law 826
subst 825 508 377 544 827
= 821 548
refl 820
law 830
subst 829 498 51 561 831
subst 822 823 697 828 832
spec 568 377 569
subst 819 820 697 833 834
refl 789
law 836
subst 818 750 697 835 837
subst 792 793 762 816 838
spec 578 697 581
subst 760 789 762 839 840
subst 760 762 704 787 841
refl 757
law 843
subst 759 751 704 842 844
+ 1 754
= 755 846
refl 752
law 848
subst 847 750 697 835 849
subst 756 757 705 845 850
* 699 1
+ 55 576
= 852 853
spec 579 131 580
spec 854 697 855
subst 702 752 705 851 856
subst 702 705 178 749 857
* 124 1
s 859
* 696 860
* 699 168
= 862 852
= 168 1
+ 377 51
+ 381 51
= 866 1
+ 51 158
+ 1 868
spec 207 158 209
+ 158 51
+ 1 871
+ 151 51
+ 5 873
= 874 8
= 238 607
spec 15 158 138
spec 876 51 877
refl 872
law 879
subst 875 871 868 878 880
spec 417 51 418
subst 867 872 869 881 882
subst 867 869 697 870 883
s 377
= 1 866
+ 377 0
s 887
+ 381 0
s 889
= 890 124
add0 377
law 892
refl 888
law 894
subst 891 887 377 893 895
addS 377 0
law 897
subst 867 888 885 896 898
refl 865
law 900
subst 886 865 885 899 901
= 168 124
= 167 1
* 131 1
* 349 5
= 906 1
+ 55 158
+ 510 151
= 909 607
refl 908
law 911
subst 910 55 1 532 912
spec 578 1 581
subst 907 908 377 913 914
= 167 64
refl 859
law 917
subst 916 124 131 669 918
subst 904 905 377 915 919
refl 860
law 921
subst 903 859 377 920 922
subst 864 885 865 902 923
subst 864 865 697 884 924
refl 861
law 926
subst 863 860 697 925 927
* 1 168
= 169 929
s 124
= 166 1
+ 131 51
+ 349 51
= 934 1
+ 51 647
+ 51 650
= 937 131
refl 936
law 939
subst 938 647 131 649 940
spec 351 51 593
subst 935 936 696 941 942
s 131
= 1 934
+ 131 0
s 946
+ 349 0
s 948
= 949 124
add0 131
law 951
refl 947
law 953
subst 950 946 131 952 954
addS 131 0
law 956
subst 935 947 944 955 957
refl 933
law 959
subst 945 933 944 958 960
= 166 124
refl 931
law 963
subst 962 124 131 669 964
subst 932 944 933 961 965
subst 932 933 696 943 966
* 931 860
refl 968
law 969
subst 930 931 696 967 970
subst 170 861 698 928 971
subst 170 698 178 858 972
subst 170 178 181 695 973
subst 161 124 5 165 974
mp 154 155 975
intro 976
mp 148 138 977
intro 978
gen 979
mp 127 140 980
intro 981
dne 982
intro 983
gen 984
intro 985
spec 129 1 138
= 0 1
imp 988 84
imp 135 989
spec 120 0 138
spec 990 1 991
mp 135 992 138
= 1 5
refl 1
law 995
subst 994 1 0 138 996
mp 988 993 997
intro 998
mp 123 987 999
intro 1000
gen 1001
mp 137 986 1002
intro 1003
= 124 0
imp 1005 84
= 6 124
imp 1007 84
all 1008
imp 1009 84
imp 1006 1010
imp 129 1011
all 1012
= 0 0
imp 1014 84
= 0 124
imp 1016 84
all 1017
imp 1018 84
imp 1015 1019
ind 129
refl 0
law 1022
mp 1014 138 1023
intro 1024
dne 1025
intro 1026
mp 1020 1021 1027
= 124 124
spec 1008 1 138
refl 124
law 1031
mp 1029 1030 1032
intro 1033
intro 1034
intro 1035
gen 1036
mp 1013 1028 1037
mp 130 1004 1038
intro 1039
= 113 17
imp 1041 84
all 1042
imp 1043 84
spec 110 5 138
= 8 17
imp 1046 84
all 1047
imp 1048 84
s 91
+ 1050 1
= 1051 17
imp 1052 84
all 1053
imp 1054 84
= 1051 5
imp 1056 84
all 1057
imp 1058 84
imp 87 1059
imp 1055 1060
v n4
s 1062
+ 1063 1
= 1064 17
imp 1065 84
all 1066
imp 1067 84
= 1064 5
imp 1069 84
all 1070
imp 1071 84
imp 87 1072
imp 1068 1073
all 1074
spec 104 6 138
spec 1075 1 1076
spec 1061 5 1077
mp 117 1078 138
spec 89 1 138
spec 88 5 1080
subst 162 5 1 138 164
mp 994 1081 1082
mp 1049 1079 1083
mp 1044 1045 1084
intro 1085
intro 1086
gen 1087
gen 1088
mp 121 1040 1089
intro 1090
nz 1
law 1092
+ 5 124
= 1094 655
+ 1 6
= 1096 653
= 6 0
imp 1097 1098
+ 1 112
= 1100 13
= 112 5
imp 1101 1102
all 1103
spec 46 124 138
spec 1104 0 1105
spec 1099 5 1106
+ 17 6
= 1108 1
+ 112 5
= 1110 1
+ 17 0
= 1 1112
add0 5
law 1114
refl 655
law 1116
subst 1113 655 5 1115 1117
subst 1111 5 655 1118 138
+ 51 13
= 1 1110
+ 51 17
+ 1122 5
= 1123 1
+ 51 18
= 1125 131
= 25 42
spec 15 5 138
spec 1127 1 1128
refl 206
law 1130
subst 1126 8 13 1129 1131
+ 1122 1
+ 51 25
= 1133 1134
spec 352 5 353
spec 1135 1 1136
subst 1124 206 1120 1132 1137
= 1110 13
= 112 1
spec 1127 51 1128
+ 17 51
= 1 1142
= 1142 1
s 1112
= 1145 124
refl 656
law 1147
subst 1146 655 5 1115 1148
addS 5 0
law 1150
subst 1144 656 6 1149 1151
refl 650
law 1153
subst 1143 650 6 1152 1154
subst 1140 650 349 1141 1155
refl 7
law 1157
subst 1139 6 349 1156 1158
subst 1111 350 1120 1138 1159
subst 1121 7 1120 1160 1158
+ 17 349
= 1162 1
+ 17 131
= 1164 1134
+ 91 8
+ 5 92
= 1166 1167
all 1168
spec 34 5 138
spec 1169 51 1170
spec 1165 1 1171
subst 1163 206 1120 1132 1172
= 1108 25
refl 1094
law 1175
subst 1174 124 131 669 1176
subst 1109 205 1120 1173 1177
subst 1109 1120 7 1161 1178
subst 1109 7 655 1119 1179
mp 1095 1107 1180
mp 1005 1093 1181
mp 84 138 1182
intro 1183
gen 1184
mp 108 138 1185
intro 1186
dne 1187
intro 1188
gen 1189
mp 111 1091 1190
intro 1191
+ 1062 1
= 1193 17
imp 1194 84
all 1195
imp 1196 84
v n5
+ 1198 1
= 1199 91
imp 1200 84
all 1201
imp 1202 84
+ 1062 8
= 1204 17
spec 1201 8 138
+ 1198 18
= 1207 1
= 1 91
+ 1062 5
= 1 1210
refl 92
law 1212
subst 1211 92 17 138 1213
refl 17
law 1215
subst 1209 17 92 1214 1216
= 1207 13
= 1 1062
+ 1198 17
= 1 1220
refl 1210
law 1222
subst 1221 1210 91 138 1223
refl 91
law 1225
subst 1219 91 1210 1224 1226
+ 5 1062
+ 1 1228
+ 1210 1
+ 1220 5
= 1 1231
= 1231 1
+ 1228 1
+ 17 1198
+ 1235 5
= 1236 1
+ 1 1062
+ 5 1238
spec 1169 1 1170
spec 32 1062 1240
+ 5 1193
+ 1198 5
+ 17 1243
= 1244 25
+ 1 1198
= 1199 1246
spec 15 1062 138
spec 1247 1 1248
refl 1242
law 1250
subst 1245 1193 1238 1249 1251
+ 1235 1
+ 17 1199
= 1253 1254
+ 91 5
+ 1256 1
= 1257 1166
all 1258
spec 23 5 138
spec 1259 1062 1260
spec 1255 1 1261
subst 1237 1242 1239 1252 1262
subst 1237 1239 1229 1241 1263
= 1231 13
spec 1247 5 1248
refl 1230
law 1267
subst 1265 1210 1228 1266 1268
subst 1233 1234 1229 1264 1269
subst 1232 1230 1229 1270 1268
+ 1062 13
+ 5 17
+ 1198 1273
= 1274 1
+ 1 1210
+ 5 1220
= 1277 8
refl 1276
law 1279
subst 1278 1210 1228 1266 1280
+ 1198 8
+ 5 1199
= 1282 1283
v n6
+ 1285 8
+ 1285 1
+ 5 1287
= 1286 1288
all 1289
spec 34 1062 138
spec 1290 1 1291
spec 1284 5 1292
subst 1275 1276 1229 1281 1293
= 1207 1199
refl 1204
law 1296
subst 1295 8 13 1129 1297
subst 1208 1272 1229 1294 1298
subst 1208 1229 1230 1271 1299
subst 1218 1210 91 1227 1300
subst 1208 92 17 1217 1301
mp 1205 1206 1302
intro 1303
mp 1203 138 1304
intro 1305
gen 1306
mp 95 138 1307
intro 1308
dne 1309
mp 1197 138 1310
intro 1311
gen 1312
mp 95 138 1313
intro 1314
dne 1315
intro 1316
intro 1317
gen 1318
gen 1319
gen 1320
mp 105 1192 1321
intro 1322
= 655 1
spec 85 0 138
= 1112 1
subst 1326 5 1 138 1115
mp 1324 1325 1327
intro 1328
intro 1329
gen 1330
gen 1331
mp 90 1323 1332
intro 1333
+ 91 17
* 1335 5
= 1336 1
* 1 18
* 5 1335
= 1339 1
* 1 17
+ 1341 64
* 5 91
* 5 17
+ 1343 1344
= 1345 1
+ 70 64
* 91 5
+ 1348 1344
+ 1348 1
= 1349 1350
spec 66 1 138
spec 65 5 1352
refl 1347
law 1354
subst 1351 64 59 1353 1355
+ 1 1344
= 1345 1357
spec 65 17 1352
refl 1342
law 1360
subst 1358 1341 70 1359 1361
subst 1346 1347 77 1356 1362
* 5 92
+ 1343 59
= 1364 1365
spec 73 17 468
spec 1366 5 1367
subst 1340 1342 77 1363 1368
* 1335 1
* 1 1335
= 1370 1371
spec 66 18 138
spec 1372 1 1373
subst 1337 1338 77 1369 1374
gen 1375
gen 1376
gen 1377
mp 81 1334 1378
intro 1379
* 17 1094
* 17 124
+ 69 1382
= 1381 1383
imp 72 1384
all 1385
* 5 653
* 5 0
+ 59 1388
= 1387 1389
ind 72
* 17 655
= 1392 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1396 1397
* 17 0
= 1 1399
mul0 5
law 1401
refl 1388
law 1403
subst 1400 1388 0 1402 1404
refl 1395
law 1406
subst 1398 0 1388 1405 1407
= 1 1396
add0 59
law 1410
subst 1409 1395 59 1411 1407
subst 1394 1395 1389 1408 1412
= 1392 70
refl 1387
law 1415
subst 1414 653 1 659 1416
subst 1393 59 1389 1413 1417
mp 1390 1391 1418
* 91 1108
= 1420 1
* 17 9
s 18
* 91 1423
= 1424 1
+ 68 17
* 91 18
+ 1427 91
= 1428 1
+ 71 17
* 91 17
+ 1431 1348
+ 1432 91
= 1433 1
+ 70 17
+ 69 1435
+ 1348 91
+ 1431 1437
+ 1431 1
= 1438 1439
* 91 6
= 1 1441
mulS 17 1
law 1443
refl 1382
law 1445
subst 1442 1382 1435 1444 1446
refl 1436
law 1448
subst 1440 1435 1382 1447 1449
+ 1432 1
+ 1431 1350
= 1451 1452
* 1062 91
+ 1454 5
+ 1455 1
+ 1454 8
= 1456 1457
all 1458
spec 23 69 138
spec 1459 70 1460
spec 1453 17 1461
subst 1434 1436 1383 1450 1462
+ 1 91
= 1428 1464
refl 1426
law 1466
subst 1465 68 71 138 1467
subst 1429 1430 1383 1463 1468
mulS 17 8
law 1470
subst 1425 1426 1383 1469 1471
* 91 1
= 1420 1473
addS 5 1
law 1475
refl 1381
law 1477
subst 1474 1094 9 1476 1478
subst 1421 1422 1383 1472 1479
intro 1480
gen 1481
mp 1386 1419 1482
gen 1483
gen 1484
mp 75 1380 1485
intro 1486
* 5 124
* 124 5
= 1488 1489
imp 65 1490
all 1491
* 1 0
= 1493 48
ind 65
= 1388 1
* 0 5
= 1 1497
spec 49 1 138
refl 48
law 1500
subst 1498 48 0 1499 1501
mul0 1
law 1503
subst 1496 0 48 1502 1504
mp 1494 1495 1505
* 17 6
= 1507 1
+ 59 5
+ 69 17
= 1510 1
+ 64 5
* 6 17
= 1 1513
spec 62 1 138
spec 61 5 1515
refl 1489
law 1517
subst 1514 1489 1512 1516 1518
= 1510 42
refl 1509
law 1521
subst 1520 59 64 138 1522
subst 1511 1512 1489 1519 1523
mulS 5 1
law 1525
subst 1508 1509 1489 1524 1526
intro 1527
gen 1528
mp 1492 1506 1529
gen 1530
mp 67 1487 1531
intro 1532
* 6 124
+ 1488 124
= 1534 1535
imp 61 1536
all 1537
* 124 0
+ 1493 0
= 1539 1540
ind 61
* 6 0
= 1543 1
+ 1388 0
= 1 1545
add0 1493
law 1547
refl 1540
law 1549
subst 1546 1540 1493 1548 1550
= 1 1388
refl 1493
law 1553
subst 1552 1493 0 1504 1554
subst 988 1493 1540 1551 1555
mul0 124
law 1557
subst 1544 0 1540 1556 1558
mp 1541 1542 1559
* 112 6
= 1561 1
+ 58 6
* 112 5
+ 1564 112
= 1565 1
+ 60 6
+ 69 5
+ 1568 112
= 1569 1
+ 60 5
s 1571
+ 1568 17
s 1573
= 1574 1
+ 1509 1
s 1576
+ 1510 5
s 1578
= 1579 1
+ 1509 124
+ 1510 6
= 1582 1096
= 1 1507
refl 1488
law 1585
subst 1584 1488 1509 1526 1586
refl 1581
law 1588
subst 1583 1509 1488 1587 1589
= 1 1582
addS 1509 1
law 1592
subst 1591 1581 1577 1593 1589
subst 1580 1581 1535 1590 1594
= 1574 124
+ 1568 1
+ 1397 5
= 1597 1598
+ 1431 5
+ 1600 1
+ 1439 5
= 1601 1602
all 1603
spec 29 59 138
spec 1604 1 1605
spec 1599 5 1606
refl 1572
law 1608
subst 1596 1571 1576 1607 1609
subst 1575 1577 1535 1595 1610
addS 60 5
law 1612
subst 1570 1572 1535 1611 1613
= 1565 1100
refl 1563
law 1616
subst 1615 58 60 138 1617
subst 1566 1567 1535 1614 1618
mulS 6 1
law 1620
subst 1562 1563 1535 1619 1621
intro 1622
gen 1623
mp 1538 1560 1624
gen 1625
mp 63 1533 1626
intro 1627
* 51 124
= 1629 124
imp 56 1630
all 1631
* 51 0
= 1633 0
ind 56
mul0 51
law 1636
mp 1634 1635 1637
* 51 6
= 1639 1
+ 55 51
+ 510 51
= 1642 1
+ 55 0
s 1644
+ 510 0
s 1646
= 1647 1
s 55
s 510
= 1650 124
refl 1649
law 1652
subst 1651 55 1 138 1653
= 1647 124
add0 55
law 1656
refl 1645
law 1658
subst 1655 1644 55 1657 1659
subst 1648 1649 124 1654 1660
addS 55 0
law 1662
subst 1643 1645 124 1661 1663
mulS 51 1
law 1665
subst 1640 1641 124 1664 1666
intro 1667
gen 1668
mp 1632 1638 1669
mp 57 1628 1670
intro 1671
= 452 1
+ 1493 1
+ 1388 5
= 1675 1
spec 3 1 138
= 1675 13
refl 1674
law 1679
subst 1678 1493 0 1504 1680
subst 1676 2 1 1677 1681
mulS 1 0
law 1683
subst 1673 1674 1 1682 1684
gen 1685
mp 54 1672 1686
intro 1687
* 0 124
= 1689 0
imp 49 1690
all 1691
* 0 0
= 1693 0
ind 49
mul0 0
law 1696
mp 1694 1695 1697
* 0 6
= 1699 1
+ 48 0
+ 1497 0
= 1702 1
add0 48
law 1704
subst 1703 48 0 138 1705
mulS 0 1
law 1707
subst 1700 1701 0 1706 1708
intro 1709
gen 1710
mp 1692 1698 1711
mp 50 1688 1712
intro 1713
= 92 25
= 91 17
imp 1715 1716
= 1193 8
= 1062 5
imp 1718 1719
all 1720
spec 40 17 138
spec 1721 5 1722
spec 1717 1 1723
= 1256 1
+ 5 91
= 1726 1
spec 14 5 648
subst 1727 13 8 1728 138
= 92 1464
spec 15 17 138
spec 1730 1 1731
subst 1725 42 8 1729 1732
mp 36 1724 1733
intro 1734
gen 1735
gen 1736
gen 1737
mp 47 1714 1738
intro 1739
+ 17 124
= 1741 1094
imp 1742 37
imp 38 1743
all 1744
= 655 653
imp 1746 82
ind 38
= 17 1
subst 1326 653 1 659 138
subst 1749 655 1 1750 1118
intro 1751
mp 1747 1748 1752
s 25
= 1754 9
inj 25 8
law 1756
s 1256
= 1758 1
+ 91 6
= 1760 1
subst 1761 1094 9 1476 138
= 1 1760
addS 17 1
law 1764
refl 1741
law 1766
subst 1763 1741 1754 1765 1767
subst 1759 1741 9 1762 1768
mp 1755 1757 1769
mp 36 138 1770
intro 1771
intro 1772
gen 1773
mp 1745 1753 1774
gen 1775
gen 1776
mp 41 1740 1777
intro 1778
+ 91 18
= 1780 1
+ 1335 5
= 1782 1
+ 1273 1
+ 17 91
+ 1785 1
+ 17 92
= 1786 1787
spec 1259 17 1260
spec 1788 1 1789
= 1782 13
spec 1730 5 1731
refl 19
law 1793
subst 1791 18 1273 1792 1794
subst 1783 1784 31 1790 1795
= 1 1782
+ 1335 1
+ 91 25
= 1798 1799
= 1230 1204
all 1801
spec 23 17 138
spec 1802 5 1803
spec 1800 1 1804
subst 1797 19 20 1805 1794
subst 1781 19 31 1796 1806
gen 1807
gen 1808
gen 1809
mp 35 1779 1810
intro 1811
+ 17 13
+ 1256 17
= 1 1814
spec 1802 1 1803
spec 1258 5 1816
refl 26
law 1818
subst 1815 26 1813 1817 1819
= 1780 92
refl 20
law 1822
subst 1821 8 13 1129 1823
subst 1781 1813 26 1820 1824
subst 1783 20 26 1825 1805
gen 1826
gen 1827
gen 1828
mp 30 1812 1829
intro 1830
+ 18 124
+ 17 1094
= 1832 1833
imp 21 1834
all 1835
+ 8 0
+ 5 653
= 1837 1838
ind 21
+ 18 0
= 1841 1
= 18 25
= 1 655
refl 653
law 1845
subst 1844 653 1 659 1846
refl 8
law 1848
subst 1843 1 653 1847 1849
add0 8
law 1851
subst 1842 8 1838 1850 1852
mp 1839 1840 1853
+ 1335 6
= 1855 1
s 19
s 1782
= 1858 1
s 20
s 1780
= 1861 1
+ 17 9
+ 91 1423
= 1864 92
= 1 1108
subst 1866 1094 9 1476 1176
refl 1863
law 1868
subst 1865 9 1094 1867 1869
= 1 1864
addS 17 8
law 1872
subst 1871 1863 1860 1873 1869
subst 1862 1863 1833 1870 1874
= 1858 124
refl 1857
law 1877
subst 1876 19 20 138 1878
subst 1859 1860 1833 1875 1879
addS 18 1
law 1881
subst 1856 1857 1833 1880 1882
intro 1883
gen 1884
mp 1836 1854 1885
gen 1886
gen 1887
mp 24 1831 1888
intro 1889
+ 124 5
= 1094 1891
imp 14 1892
all 1893
= 653 2
ind 14
+ 0 5
= 1 1897
refl 2
law 1899
subst 1898 2 1 1677 1900
subst 1324 1 2 1901 659
mp 1895 1896 1902
= 1423 1
s 13
+ 6 17
= 1 1906
spec 11 1 138
spec 10 5 1908
refl 1891
law 1910
subst 1907 1891 1905 1909 1911
= 1423 124
refl 9
law 1914
subst 1913 8 13 138 1915
subst 1904 1905 1891 1912 1916
subst 1109 9 1891 1917 1476
intro 1918
gen 1919
mp 1894 1903 1920
gen 1921
mp 16 1890 1922
intro 1923
+ 6 124
s 1094
= 1925 1926
imp 10 1927
all 1928
+ 124 0
= 1930 654
ind 10
+ 6 0
= 1933 1
subst 1007 1 653 1847 1032
add0 124
law 1936
subst 1934 124 654 1935 1937
mp 1931 1932 1938
+ 112 6
= 1940 1
s 7
s 1110
= 1943 1
s 9
s 1423
= 1946 124
refl 1945
law 1948
subst 1947 9 1094 1867 1949
= 1943 124
refl 1942
law 1952
subst 1951 7 9 138 1953
subst 1944 1945 1926 1950 1954
addS 6 1
law 1956
subst 1941 1942 1926 1955 1957
intro 1958
gen 1959
mp 1929 1939 1960
gen 1961
mp 12 1924 1962
intro 1963
+ 0 124
= 1965 124
imp 3 1966
all 1967
+ 0 0
= 1969 0
ind 3
add0 0
law 1972
mp 1970 1971 1973
+ 0 6
= 1975 1
s 2
s 1897
= 1978 124
refl 1977
law 1980
subst 1979 2 1 138 1981
addS 0 1
law 1983
subst 1976 1977 124 1982 1984
intro 1985
gen 1986
mp 1968 1974 1987
mp 4 1964 1988"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ n0) * n1) = (Nat.succ (n0 * (n0 * n0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ n0) * n1) = (Nat.succ (n0 * (n0 * n0))))))) :=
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
