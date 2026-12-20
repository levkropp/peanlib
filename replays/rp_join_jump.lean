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
  peanis_table% "v n2
v n1
v n0
* 0 2
s 3
* 1 4
+ 5 2
* 0 6
s 7
* 0 1
s 9
* 10 4
= 8 11
all 12
all 13
all 14"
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
v n3
* 76 5
s 77
* 17 78
+ 79 5
* 76 80
s 81
= 82 1
* 17 17
* 5 84
* 1 85
* 1 17
* 5 17
+ 87 88
+ 86 89
+ 39 90
s 57
s 58
* 92 93
* 76 17
s 95
* 96 78
= 1 97
= 97 1
+ 39 88
+ 39 87
* 100 101
* 17 76
+ 39 103
* 5 76
+ 39 105
* 104 106
= 107 1
+ 86 88
+ 101 109
* 76 76
* 17 111
* 5 112
+ 113 103
+ 106 114
= 115 1
+ 87 109
+ 39 117
+ 105 114
+ 39 119
+ 39 1
= 120 121
+ 113 1
+ 105 123
+ 105 1
+ 113 125
= 124 126
v n4
* 17 128
+ 129 8
+ 129 1
+ 5 131
= 130 132
all 133
hyp
spec 34 87 135
spec 134 86 136
spec 127 88 137
refl 118
law 139
subst 122 117 90 138 140
+ 106 1
+ 39 125
= 142 143
+ 39 5
+ 145 1
+ 39 8
= 146 147
all 148
spec 23 39 135
spec 149 87 150
spec 144 109 151
subst 116 118 91 141 152
* 39 101
* 88 101
+ 154 155
* 39 106
* 103 106
+ 157 158
= 159 1
+ 101 155
+ 106 158
= 162 142
= 158 1
+ 88 86
+ 103 1
+ 1 103
= 166 167
spec 15 88 135
spec 168 86 169
* 88 39
* 88 87
+ 171 172
* 103 39
* 103 105
+ 174 175
= 176 1
+ 88 172
+ 103 175
= 179 166
= 175 1
* 1 84
* 5 182
* 5 111
* 17 184
= 185 1
* 52 84
* 88 1
* 5 58
= 188 189
spec 74 1 135
spec 73 5 191
spec 190 84 192
* 47 84
* 57 111
* 1 111
= 195 196
= 58 87
spec 54 5 135
spec 198 1 199
refl 194
law 201
subst 197 47 52 200 202
= 1 195
* 77 1
* 76 47
= 205 206
all 207
spec 74 5 135
spec 208 1 209
spec 72 84 210
subst 204 194 183 211 202
subst 186 194 187 203 212
subst 186 187 86 193 213
* 17 87
* 5 215
* 76 105
* 17 217
= 218 58
= 217 1
* 87 17
* 105 1
* 76 1
* 5 223
= 222 224
spec 73 17 191
spec 225 17 226
* 58 17
* 77 76
* 1 76
= 229 230
= 223 230
spec 54 17 135
spec 232 1 233
refl 228
law 235
subst 231 58 87 234 236
= 1 229
* 128 5
* 239 1
* 128 47
= 240 241
all 242
spec 74 17 135
spec 243 1 244
spec 207 17 245
subst 238 228 215 246 236
subst 220 228 221 237 247
subst 220 221 182 227 248
refl 216
law 250
subst 219 215 182 249 251
* 103 1
* 17 223
= 253 254
spec 208 17 209
spec 255 87 256
subst 181 216 183 252 257
subst 181 183 86 214 258
refl 178
law 260
subst 180 172 86 259 261
+ 1 175
= 176 263
spec 41 88 135
refl 173
law 266
subst 264 171 88 265 267
subst 177 178 165 262 268
* 103 121
+ 174 253
= 270 271
* 76 128
* 273 8
* 273 5
* 273 1
+ 275 276
= 274 277
all 278
spec 62 88 135
spec 279 39 280
spec 272 87 281
subst 164 173 165 269 282
subst 164 165 109 170 283
refl 161
law 285
subst 163 155 109 284 286
+ 1 158
= 159 288
= 157 1
* 39 39
* 39 87
+ 291 292
* 39 105
+ 291 294
= 295 1
+ 39 292
+ 39 294
= 298 121
spec 44 87 135
refl 297
law 301
subst 299 292 87 300 302
+ 1 294
= 295 304
spec 44 39 135
refl 293
law 307
subst 305 291 39 306 308
subst 296 297 101 303 309
* 39 121
+ 291 43
= 311 312
* 39 8
* 39 5
+ 315 43
= 314 316
all 317
spec 62 39 135
spec 318 39 319
spec 313 87 320
subst 290 293 101 310 321
refl 156
law 323
subst 289 154 101 322 324
subst 160 161 110 287 325
* 104 1
+ 43 253
= 327 328
* 145 1
+ 43 47
= 330 331
all 332
spec 68 39 135
spec 333 88 334
spec 329 101 335
subst 108 156 110 326 336
subst 108 110 91 153 337
* 100 93
* 104 78
= 340 327
= 78 1
+ 87 39
+ 1 105
= 125 344
spec 15 87 135
spec 345 39 346
s 87
+ 105 39
= 1 349
= 349 1
+ 87 0
s 352
+ 105 0
s 354
s 1
= 355 356
add0 87
law 358
refl 353
law 360
subst 357 352 87 359 361
addS 87 0
law 363
subst 351 353 348 362 364
refl 343
law 366
subst 350 343 348 365 367
= 78 356
refl 93
law 370
subst 369 58 87 234 371
subst 342 348 343 368 372
subst 342 343 101 347 373
refl 339
law 375
subst 341 93 101 374 376
* 1 78
= 97 378
= 96 1
+ 88 39
spec 168 39 169
s 88
+ 103 39
= 1 384
= 384 1
+ 88 0
s 387
+ 103 0
s 389
= 390 356
add0 88
law 392
refl 388
law 394
subst 391 387 88 393 395
addS 88 0
law 397
subst 386 388 383 396 398
refl 381
law 400
subst 385 381 383 399 401
= 96 356
spec 232 5 233
refl 92
law 405
subst 403 57 88 404 406
subst 380 383 381 402 407
subst 380 381 100 382 408
refl 94
law 410
subst 379 92 100 409 411
subst 99 339 102 377 412
subst 99 102 91 338 413
subst 98 94 91 414 411
+ 90 39
+ 105 103
+ 113 417
+ 418 39
= 419 1
+ 39 89
+ 86 421
+ 113 121
+ 39 123
= 423 424
* 128 128
* 76 426
* 17 427
+ 428 8
+ 428 1
+ 5 430
= 429 431
all 432
spec 34 86 135
spec 433 39 434
spec 425 89 435
+ 89 39
+ 86 437
+ 417 39
+ 113 439
= 440 123
= 439 1
+ 87 100
+ 105 121
= 444 143
spec 134 39 136
spec 445 88 446
+ 87 381
+ 105 384
= 449 125
refl 448
law 451
subst 450 381 100 382 452
+ 417 1
+ 105 166
= 454 455
+ 129 5
+ 457 1
= 458 130
all 459
spec 23 87 135
spec 460 88 461
spec 456 39 462
subst 442 448 443 453 463
subst 442 443 421 447 464
refl 438
law 466
subst 441 437 421 465 467
+ 418 1
+ 113 454
= 469 470
+ 428 5
+ 472 1
= 473 429
all 474
spec 23 86 135
spec 475 89 476
spec 471 39 477
subst 420 438 422 468 478
subst 420 422 91 436 479
s 90
= 1 419
+ 90 0
s 483
+ 418 0
s 485
= 486 356
add0 90
law 488
refl 484
law 490
subst 487 483 90 489 491
addS 90 0
law 493
subst 420 484 481 492 494
refl 416
law 496
subst 482 416 481 495 497
= 82 356
* 5 93
+ 500 1
* 17 501
= 81 1
* 1 88
+ 504 5
+ 1 505
* 17 506
* 5 103
+ 508 17
+ 5 509
* 76 510
= 511 1
* 17 505
+ 58 513
* 76 509
+ 77 515
= 516 1
+ 87 513
+ 105 515
= 519 125
= 515 1
* 17 504
+ 522 57
* 76 508
+ 524 95
= 525 1
+ 86 57
+ 113 95
= 528 123
refl 527
law 530
subst 529 57 88 404 531
+ 1 95
= 525 533
= 524 1
* 17 88
* 1 536
* 76 103
* 5 538
= 539 47
= 538 1
* 88 17
spec 255 17 256
* 57 17
* 95 76
= 545 230
refl 544
law 547
subst 546 57 88 404 548
= 1 545
* 95 1
* 76 58
= 551 552
spec 243 5 244
spec 553 17 554
subst 550 544 536 555 548
subst 541 544 542 549 556
subst 541 542 85 543 557
refl 537
law 559
subst 540 536 85 558 560
* 87 88
spec 225 88 226
* 58 88
* 77 103
* 1 103
= 565 566
refl 564
law 568
subst 567 58 87 234 569
= 1 565
spec 207 88 245
subst 571 564 522 572 569
subst 535 564 562 570 573
subst 535 562 537 563 574
subst 535 537 86 561 575
refl 523
law 577
subst 534 522 86 576 578
subst 526 527 109 532 579
+ 508 1
* 76 581
+ 524 223
= 582 583
* 128 8
* 128 1
+ 239 586
= 585 587
all 588
spec 62 17 135
spec 589 504 590
spec 584 5 591
subst 521 523 109 580 592
refl 518
law 594
subst 520 513 109 593 595
+ 1 515
= 516 597
refl 514
law 599
subst 598 58 87 234 600
subst 517 518 117 596 601
* 76 8
+ 77 223
= 603 604
spec 589 1 590
spec 605 505 606
subst 512 514 117 602 607
subst 512 117 90 138 608
= 81 223
= 80 1
+ 505 1
+ 509 5
= 613 1
+ 504 13
+ 508 8
+ 5 581
= 616 617
* 17 273
+ 619 8
+ 619 1
+ 5 621
= 620 622
all 623
spec 34 504 135
spec 624 1 625
spec 618 5 626
+ 504 8
+ 508 18
= 629 581
+ 1 17
= 25 631
spec 15 5 135
spec 632 1 633
refl 628
law 635
subst 630 8 13 634 636
+ 509 1
+ 508 25
= 638 639
+ 619 5
+ 641 1
= 642 620
all 643
spec 23 504 135
spec 644 5 645
spec 640 1 646
subst 614 628 615 637 647
subst 614 615 506 627 648
= 80 13
= 79 1
* 5 101
* 17 106
= 653 1
+ 5 504
spec 632 504 633
* 5 39
* 5 87
+ 657 658
* 17 39
* 17 105
+ 660 661
= 662 1
+ 5 658
+ 17 661
= 665 25
= 661 1
* 52 17
spec 190 17 192
* 47 17
* 57 76
= 671 230
refl 670
law 673
subst 672 47 52 200 674
= 1 671
spec 72 17 210
subst 676 670 658 677 674
subst 667 670 668 675 678
subst 667 668 504 669 679
refl 664
law 681
subst 666 658 504 680 682
+ 1 661
= 662 684
spec 41 5 135
refl 659
law 687
subst 685 657 5 686 688
subst 663 664 655 683 689
* 17 121
+ 660 58
= 691 692
all 605
spec 62 5 135
spec 694 39 695
spec 693 87 696
subst 654 659 655 690 697
subst 654 655 505 656 698
= 79 58
refl 500
law 701
subst 700 93 101 374 702
subst 651 652 505 699 703
refl 501
law 705
subst 650 500 505 704 706
subst 611 612 506 649 707
refl 502
law 709
subst 610 501 506 708 710
subst 503 507 90 609 711
s 502
refl 713
law 714
subst 499 502 90 712 715
subst 83 481 416 498 716
subst 83 416 91 480 717
subst 83 91 94 415 718
gen 719
gen 720
gen 721
intro 722
* 57 356
* 5 356
* 17 725
= 724 726
imp 72 727
all 728
* 47 0
* 1 0
* 5 731
= 730 732
ind 72
* 57 0
= 735 1
= 0 1
* 5 0
* 17 0
= 739 58
= 1 738
mul0 1
law 742
refl 731
law 744
subst 741 731 0 743 745
refl 738
law 747
subst 740 0 731 746 748
= 1 739
mul0 5
law 751
subst 750 738 0 752 748
subst 737 738 732 749 753
mul0 47
law 755
subst 736 0 732 754 756
mp 733 734 757
* 95 6
= 759 1
+ 70 57
* 95 5
+ 762 95
= 763 1
+ 71 57
* 76 57
+ 766 95
= 767 1
+ 47 5
* 17 769
+ 57 17
* 76 771
= 772 223
* 17 6
= 1 774
mulS 5 1
law 776
refl 725
law 778
subst 775 725 769 777 779
refl 770
law 781
subst 773 769 725 780 782
= 1 772
+ 57 1
* 76 785
+ 766 223
= 786 787
spec 589 47 590
spec 788 5 789
subst 784 770 765 790 782
subst 768 770 726 783 791
= 763 533
refl 761
law 794
subst 793 70 71 135 795
subst 764 765 726 792 796
mulS 57 1
law 798
subst 760 761 726 797 799
intro 800
gen 801
mp 729 758 802
gen 803
gen 804
mp 75 723 805
intro 806
+ 76 17
* 808 5
= 809 1
* 1 18
* 5 808
= 812 1
+ 87 52
+ 105 88
= 815 1
+ 58 52
+ 77 88
+ 77 1
= 818 819
spec 54 1 135
spec 53 5 821
refl 817
law 823
subst 820 52 47 822 824
+ 1 88
= 815 826
spec 53 17 821
refl 814
law 829
subst 827 87 58 828 830
subst 816 817 65 825 831
+ 76 1
* 5 833
+ 105 47
= 834 835
spec 62 1 135
spec 61 17 837
spec 836 5 838
subst 813 814 65 832 839
* 808 1
* 1 808
= 841 842
spec 54 18 135
spec 843 1 844
subst 810 811 65 840 845
gen 846
gen 847
gen 848
mp 69 807 849
intro 850
+ 5 356
* 17 852
* 17 356
+ 57 854
= 853 855
imp 60 856
all 857
+ 1 0
* 5 859
+ 47 738
= 860 861
ind 60
+ 5 0
* 17 864
= 865 1
= 57 1
+ 47 0
+ 57 0
= 869 785
refl 868
law 871
subst 870 0 738 753 872
= 1 869
add0 47
law 875
subst 874 868 47 876 872
subst 867 868 861 873 877
= 865 58
add0 1
law 880
refl 860
law 882
subst 879 859 1 881 883
subst 866 47 861 878 884
mp 862 863 885
+ 17 6
* 76 887
= 888 1
* 17 9
s 18
* 76 891
= 892 1
+ 56 17
* 76 18
+ 895 76
= 896 1
+ 59 17
+ 95 77
+ 899 76
= 900 1
+ 58 17
+ 57 902
+ 77 76
+ 95 904
+ 95 1
= 905 906
* 76 6
= 1 908
mulS 17 1
law 910
refl 854
law 912
subst 909 854 902 911 913
refl 903
law 915
subst 907 902 854 914 916
+ 899 1
+ 95 819
= 918 919
* 128 76
+ 921 5
+ 922 1
+ 921 8
= 923 924
all 925
spec 23 57 135
spec 926 58 927
spec 920 17 928
subst 901 903 855 917 929
+ 1 76
= 896 931
refl 894
law 933
subst 932 56 59 135 934
subst 897 898 855 930 935
mulS 17 8
law 937
subst 893 894 855 936 938
= 888 223
addS 5 1
law 941
refl 853
law 943
subst 940 852 9 942 944
subst 889 890 855 939 945
intro 946
gen 947
mp 858 886 948
gen 949
gen 950
mp 63 851 951
intro 952
* 356 5
= 725 954
imp 53 955
all 956
= 731 36
ind 53
= 738 1
* 0 5
= 1 961
spec 37 1 135
refl 36
law 964
subst 962 36 0 963 965
subst 960 0 36 966 743
mp 958 959 967
= 774 1
= 771 1
+ 52 5
* 6 17
= 1 972
spec 50 1 135
spec 49 5 974
refl 954
law 976
subst 973 954 971 975 977
= 771 631
refl 769
law 980
subst 979 47 52 135 981
subst 970 971 954 978 982
subst 969 769 954 983 777
intro 984
gen 985
mp 957 968 986
gen 987
mp 55 953 988
intro 989
* 6 356
+ 725 356
= 991 992
imp 49 993
all 994
* 356 0
+ 731 0
= 996 997
ind 49
* 6 0
= 1000 1
+ 738 0
= 1 1002
add0 731
law 1004
refl 997
law 1006
subst 1003 997 731 1005 1007
subst 737 731 997 1008 746
mul0 356
law 1010
subst 1001 0 997 1009 1011
mp 998 999 1012
s 17
* 1014 6
= 1015 1
+ 46 6
* 1014 5
+ 1018 1014
= 1019 1
+ 48 6
+ 57 5
+ 1022 1014
= 1023 1
+ 48 5
s 1025
+ 1022 17
s 1027
= 1028 1
+ 769 1
s 1030
+ 771 5
s 1032
= 1033 1
+ 769 356
+ 771 6
+ 1 6
= 1036 1037
refl 1035
law 1039
subst 1038 769 725 780 1040
= 1 1036
addS 769 1
law 1043
subst 1042 1035 1031 1044 1040
subst 1034 1035 992 1041 1045
= 1028 356
+ 1022 1
+ 785 5
= 1048 1049
+ 95 5
+ 1051 1
+ 906 5
= 1052 1053
all 1054
spec 29 47 135
spec 1055 1 1056
spec 1050 5 1057
refl 1026
law 1059
subst 1047 1025 1030 1058 1060
subst 1029 1031 992 1046 1061
addS 48 5
law 1063
subst 1024 1026 992 1062 1064
+ 1 1014
= 1019 1066
refl 1017
law 1068
subst 1067 46 48 135 1069
subst 1020 1021 992 1065 1070
mulS 6 1
law 1072
subst 1016 1017 992 1071 1073
intro 1074
gen 1075
mp 995 1013 1076
gen 1077
mp 51 990 1078
intro 1079
* 39 356
= 1081 356
imp 44 1082
all 1083
* 39 0
= 1085 0
ind 44
mul0 39
law 1088
mp 1086 1087 1089
* 39 6
= 1091 1
+ 43 39
+ 315 39
= 1094 1
+ 43 0
s 1096
+ 315 0
s 1098
= 1099 1
s 43
s 315
= 1102 356
refl 1101
law 1104
subst 1103 43 1 135 1105
= 1099 356
add0 43
law 1108
refl 1097
law 1110
subst 1107 1096 43 1109 1111
subst 1100 1101 356 1106 1112
addS 43 0
law 1114
subst 1095 1097 356 1113 1115
mulS 39 1
law 1117
subst 1092 1093 356 1116 1118
intro 1119
gen 1120
mp 1084 1090 1121
mp 45 1080 1122
intro 1123
= 657 1
+ 731 1
+ 738 5
= 1127 1
spec 3 1 135
= 1127 13
refl 1126
law 1131
subst 1130 731 0 743 1132
subst 1128 2 1 1129 1133
mulS 1 0
law 1135
subst 1125 1126 1 1134 1136
gen 1137
mp 42 1124 1138
intro 1139
* 0 356
= 1141 0
imp 37 1142
all 1143
* 0 0
= 1145 0
ind 37
mul0 0
law 1148
mp 1146 1147 1149
* 0 6
= 1151 1
+ 36 0
+ 961 0
= 1154 1
add0 36
law 1156
subst 1155 36 0 135 1157
mulS 0 1
law 1159
subst 1152 1153 0 1158 1160
intro 1161
gen 1162
mp 1144 1150 1163
mp 38 1140 1164
intro 1165
+ 76 18
= 1167 1
+ 808 5
= 1169 1
+ 5 17
+ 1171 1
+ 17 76
+ 1173 1
+ 17 833
= 1174 1175
+ 76 5
+ 1177 1
+ 76 8
= 1178 1179
all 1180
spec 23 5 135
spec 1181 17 1182
spec 1176 1 1183
= 1169 13
= 833 931
spec 15 17 135
spec 1186 5 1187
refl 19
law 1189
subst 1185 18 1171 1188 1190
subst 1170 1172 31 1184 1191
= 1 1169
+ 808 1
+ 76 25
= 1194 1195
+ 128 5
+ 1197 1
+ 128 8
= 1198 1199
all 1200
spec 23 17 135
spec 1201 5 1202
spec 1196 1 1203
subst 1193 19 20 1204 1190
subst 1168 19 31 1192 1205
gen 1206
gen 1207
gen 1208
mp 35 1166 1209
intro 1210
+ 17 13
+ 1177 17
= 1 1213
spec 1201 1 1202
spec 1180 5 1215
refl 26
law 1217
subst 1214 26 1212 1216 1218
= 1167 833
refl 20
law 1221
subst 1220 8 13 634 1222
subst 1168 1212 26 1219 1223
subst 1170 20 26 1224 1204
gen 1225
gen 1226
gen 1227
mp 30 1211 1228
intro 1229
+ 18 356
+ 17 852
= 1231 1232
imp 21 1233
all 1234
+ 8 0
+ 5 859
= 1236 1237
ind 21
+ 18 0
= 1240 1
= 18 25
= 1 864
refl 859
law 1244
subst 1243 859 1 881 1245
refl 8
law 1247
subst 1242 1 859 1246 1248
add0 8
law 1250
subst 1241 8 1237 1249 1251
mp 1238 1239 1252
+ 808 6
= 1254 1
s 19
s 1169
= 1257 1
s 20
s 1167
= 1260 1
+ 17 9
+ 76 891
= 1263 833
= 1 887
refl 852
law 1266
subst 1265 852 9 942 1267
refl 1262
law 1269
subst 1264 9 852 1268 1270
= 1 1263
addS 17 8
law 1273
subst 1272 1262 1259 1274 1270
subst 1261 1262 1232 1271 1275
= 1257 356
refl 1256
law 1278
subst 1277 19 20 135 1279
subst 1258 1259 1232 1276 1280
addS 18 1
law 1282
subst 1255 1256 1232 1281 1283
intro 1284
gen 1285
mp 1235 1253 1286
gen 1287
gen 1288
mp 24 1230 1289
intro 1290
+ 356 5
= 852 1292
imp 14 1293
all 1294
= 859 2
ind 14
= 864 1
+ 0 5
= 1 1299
refl 2
law 1301
subst 1300 2 1 1129 1302
subst 1298 1 2 1303 881
mp 1296 1297 1304
= 887 1
= 891 1
s 13
+ 6 17
= 1 1309
spec 11 1 135
spec 10 5 1311
refl 1292
law 1313
subst 1310 1292 1308 1312 1314
= 891 356
refl 9
law 1317
subst 1316 8 13 135 1318
subst 1307 1308 1292 1315 1319
subst 1306 9 1292 1320 942
intro 1321
gen 1322
mp 1295 1305 1323
gen 1324
mp 16 1291 1325
intro 1326
+ 6 356
s 852
= 1328 1329
imp 10 1330
all 1331
+ 356 0
s 859
= 1333 1334
ind 10
+ 6 0
= 1337 1
= 6 356
refl 356
law 1340
subst 1339 1 859 1246 1341
add0 356
law 1343
subst 1338 356 1334 1342 1344
mp 1335 1336 1345
+ 1014 6
= 1347 1
s 7
+ 1014 5
s 1350
= 1351 1
s 9
s 891
= 1354 356
refl 1353
law 1356
subst 1355 9 852 1268 1357
= 1351 356
refl 1349
law 1360
subst 1359 7 9 135 1361
subst 1352 1353 1329 1358 1362
addS 6 1
law 1364
subst 1348 1349 1329 1363 1365
intro 1366
gen 1367
mp 1332 1346 1368
gen 1369
mp 12 1327 1370
intro 1371
+ 0 356
= 1373 356
imp 3 1374
all 1375
+ 0 0
= 1377 0
ind 3
add0 0
law 1380
mp 1378 1379 1381
+ 0 6
= 1383 1
s 2
s 1299
= 1386 356
refl 1385
law 1388
subst 1387 2 1 135 1389
addS 0 1
law 1391
subst 1384 1385 356 1390 1392
intro 1393
gen 1394
mp 1376 1382 1395
mp 4 1372 1396"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ (n0 * ((n1 * (Nat.succ (n0 * n2))) + n2))) = ((Nat.succ (n0 * n1)) * (Nat.succ (n0 * n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((Nat.succ (n0 * ((n1 * (Nat.succ (n0 * n2))) + n2))) = ((Nat.succ (n0 * n1)) * (Nat.succ (n0 * n2))))))) :=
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
