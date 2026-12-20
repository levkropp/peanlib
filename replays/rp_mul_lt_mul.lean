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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 11 2
v n2
= 12 13
imp 14 6
all 15
imp 16 6
+ 13 2
v n1
= 18 19
imp 20 6
all 21
imp 22 6
* 0 13
s 24
+ 25 2
* 4 19
= 26 27
imp 28 6
all 29
imp 30 6
imp 23 31
imp 17 32
imp 9 33
all 34
all 35
all 36
all 37"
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
* 39 1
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
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 5 1
= 25 5
imp 74 68
all 75
imp 76 68
imp 73 77
all 78
all 79
v n3
+ 81 1
= 82 17
imp 83 68
all 84
imp 85 68
= 82 5
imp 87 68
all 88
imp 89 68
imp 77 90
imp 86 91
all 92
all 93
all 94
v n4
+ 96 1
= 97 81
imp 98 68
all 99
imp 100 68
+ 96 17
+ 102 1
+ 81 5
= 103 104
imp 105 68
all 106
imp 107 68
imp 77 108
imp 101 109
all 110
all 111
all 112
all 113
* 96 17
+ 115 1
* 81 5
= 116 117
imp 118 68
all 119
imp 120 68
imp 77 121
imp 101 122
all 123
all 124
all 125
all 126
s 96
* 128 17
+ 129 1
= 130 117
imp 131 68
all 132
imp 133 68
s 115
+ 135 1
= 136 129
imp 137 68
all 138
imp 139 68
v n5
* 141 81
s 142
+ 143 1
s 141
* 145 81
= 144 146
imp 147 68
all 148
imp 149 68
+ 146 1
= 151 5
imp 152 68
all 153
imp 154 68
= 144 5
imp 156 68
all 157
imp 158 68
imp 155 159
imp 150 160
v n6
* 162 96
s 163
+ 164 1
= 165 17
imp 166 68
all 167
imp 168 68
= 165 5
imp 170 68
all 171
imp 172 68
imp 77 173
imp 169 174
all 175
s 81
* 177 5
s 117
hyp
spec 94 179 180
spec 176 178 181
spec 161 55 182
+ 115 39
+ 184 1
= 185 129
imp 186 68
all 187
imp 188 68
= 136 184
imp 190 68
all 191
imp 192 68
+ 142 39
= 144 194
imp 195 68
all 196
imp 197 68
+ 194 1
= 199 5
imp 200 68
all 201
imp 202 68
imp 203 159
imp 198 204
+ 117 39
spec 176 206 181
spec 205 178 207
= 179 206
= 135 1
imp 210 159
spec 79 179 180
spec 211 206 212
* 5 81
+ 39 214
= 1 184
= 184 1
+ 214 39
* 17 96
+ 219 1
+ 1 219
= 220 221
spec 15 214 180
spec 222 39 223
+ 1 39
= 184 225
* 96 1
* 1 96
= 227 228
spec 51 81 180
spec 229 5 230
refl 206
law 232
subst 226 117 214 231 233
subst 217 218 215 224 234
subst 216 206 215 235 233
s 214
+ 219 39
= 1 238
= 238 1
+ 214 0
s 241
+ 219 0
s 243
s 1
= 244 245
add0 214
law 247
refl 242
law 249
subst 246 241 214 248 250
addS 214 0
law 252
subst 240 242 237 251 253
refl 218
law 255
subst 239 218 237 254 256
= 135 245
refl 179
law 259
subst 258 117 214 231 260
subst 210 237 218 257 261
subst 210 218 215 224 262
subst 210 215 206 236 263
mp 209 213 264
mp 193 208 265
+ 115 17
+ 267 1
= 268 129
imp 269 68
all 270
imp 271 68
= 185 267
imp 273 68
all 274
imp 275 68
+ 142 81
= 199 277
imp 278 68
all 279
imp 280 68
+ 277 1
= 282 5
imp 283 68
all 284
imp 285 68
imp 286 203
imp 281 287
+ 163 39
+ 289 1
= 290 17
imp 291 68
all 292
imp 293 68
= 290 5
imp 295 68
all 296
imp 297 68
imp 77 298
imp 294 299
all 300
+ 117 5
spec 94 206 180
spec 301 302 303
spec 288 178 304
+ 39 1
= 306 17
imp 307 68
all 308
imp 309 68
= 116 115
imp 311 68
all 312
imp 313 68
+ 142 1
= 315 142
imp 316 68
all 317
imp 318 68
= 306 5
imp 320 68
all 321
imp 322 68
+ 142 5
= 199 324
imp 325 68
all 326
imp 327 68
imp 323 328
imp 319 329
+ 163 1
= 331 163
imp 332 68
all 333
imp 334 68
+ 163 17
+ 336 1
+ 163 5
= 337 338
imp 339 68
all 340
imp 341 68
imp 77 342
imp 335 343
all 344
v n7
* 346 141
+ 347 1
= 348 81
imp 349 68
all 350
imp 351 68
+ 347 17
+ 353 1
= 354 104
imp 355 68
all 356
imp 357 68
imp 77 358
imp 352 359
all 360
all 361
spec 113 117 180
spec 362 117 363
spec 345 39 364
spec 330 5 365
spec 71 117 180
mp 314 366 367
mp 310 368 180
mp 276 305 369
= 302 178
= 267 1
imp 372 286
spec 79 302 180
spec 373 178 374
+ 5 214
= 1 129
= 129 1
+ 39 81
* 379 5
+ 39 96
* 381 17
= 382 1
* 39 5
+ 384 117
* 39 17
+ 386 115
= 387 1
+ 5 117
+ 17 115
= 390 25
refl 389
law 392
subst 391 117 214 231 393
+ 1 115
= 387 395
spec 41 5 180
refl 385
law 398
subst 396 384 5 397 399
subst 388 389 376 394 400
* 381 1
+ 40 227
= 402 403
+ 39 5
* 405 1
+ 40 44
= 406 407
all 408
spec 65 39 180
spec 409 81 410
spec 404 5 411
subst 383 385 376 401 412
* 1 17
= 129 414
= 128 1
+ 81 39
+ 1 96
= 97 418
spec 15 81 180
spec 419 39 420
+ 96 39
= 1 422
= 422 1
+ 81 0
s 425
+ 96 0
s 427
= 428 245
add0 81
law 430
refl 426
law 432
subst 429 425 81 431 433
addS 81 0
law 435
subst 424 426 177 434 436
refl 417
law 438
subst 423 417 177 437 439
subst 416 417 379 421 440
refl 178
law 442
subst 415 177 379 441 443
subst 378 380 376 413 444
subst 377 178 376 445 443
+ 214 5
spec 222 5 223
+ 1 17
= 267 449
refl 302
law 451
subst 450 117 214 231 452
subst 372 447 376 448 453
subst 372 376 178 446 454
mp 371 375 455
mp 272 370 456
mp 189 266 457
mp 140 183 458
+ 128 1
= 460 81
imp 461 68
all 462
imp 463 68
+ 145 1
= 465 96
imp 466 68
all 467
imp 468 68
* 96 5
= 151 470
imp 471 68
all 472
imp 473 68
imp 90 474
imp 469 475
s 162
+ 477 1
= 478 141
imp 479 68
all 480
imp 481 68
* 477 17
+ 483 1
* 141 5
= 484 485
imp 486 68
all 487
imp 488 68
imp 77 489
imp 482 490
all 491
s 346
+ 493 1
= 494 81
imp 495 68
all 496
imp 497 68
* 493 17
+ 499 1
= 500 117
imp 501 68
all 502
imp 503 68
imp 77 504
imp 498 505
all 506
all 507
spec 126 177 180
spec 508 17 509
spec 492 5 510
spec 476 1 511
mp 464 512 180
mp 77 513 180
mp 134 459 514
intro 515
intro 516
intro 517
gen 518
gen 519
gen 520
gen 521
intro 522
= 315 115
imp 524 68
all 525
imp 526 68
= 331 142
imp 528 68
all 529
imp 530 68
+ 214 227
+ 142 532
= 533 115
spec 529 532 180
+ 219 49
+ 163 536
* 1 81
= 537 538
+ 141 5
= 1 141
+ 162 17
= 1 542
refl 540
law 544
subst 543 540 96 180 545
refl 96
law 547
subst 541 96 540 546 548
* 542 5
+ 219 550
+ 163 551
* 542 1
= 552 553
= 1 81
+ 96 5
= 1 556
refl 82
law 558
subst 557 82 17 180 559
refl 17
law 561
subst 555 17 82 560 562
= 552 1
* 1 141
* 81 141
+ 214 566
+ 565 567
+ 49 568
* 540 82
* 542 556
= 1 571
= 571 1
+ 5 141
+ 1 81
* 574 575
+ 17 162
+ 5 96
* 577 578
= 579 1
+ 49 214
+ 565 566
+ 581 582
* 5 17
+ 584 219
* 5 162
* 96 162
+ 586 587
+ 585 588
= 589 1
+ 214 582
+ 49 591
+ 219 588
+ 584 593
+ 584 1
= 594 595
+ 586 1
+ 219 597
+ 586 220
= 598 599
+ 566 8
+ 566 1
+ 5 602
= 601 603
all 604
spec 34 214 180
spec 605 565 606
spec 600 566 607
refl 592
law 609
subst 596 591 568 608 610
+ 585 1
+ 584 220
= 612 613
* 17 81
+ 615 5
+ 616 1
+ 615 8
= 617 618
all 619
spec 23 49 180
spec 620 214 621
spec 614 582 622
subst 590 592 569 611 623
* 5 575
* 141 575
+ 625 626
* 17 578
* 162 578
+ 628 629
= 630 1
+ 581 626
+ 585 629
= 633 612
= 629 1
* 141 1
+ 636 142
* 162 5
+ 638 163
= 639 1
+ 565 142
+ 586 163
= 642 597
* 162 1
* 1 162
= 644 645
spec 51 141 180
spec 646 81 647
refl 641
law 649
subst 643 142 566 648 650
+ 1 163
= 639 652
spec 646 1 647
refl 637
law 655
subst 653 636 565 654 656
subst 640 641 582 651 657
* 162 8
+ 638 644
= 659 660
* 346 8
* 346 5
* 346 1
+ 663 664
= 662 665
all 666
spec 59 141 180
spec 667 1 668
spec 661 81 669
subst 635 637 582 658 670
refl 632
law 672
subst 634 626 582 671 673
+ 1 629
= 630 675
= 628 1
+ 44 214
+ 54 219
= 679 221
= 55 414
spec 51 5 180
spec 681 1 682
refl 678
law 684
subst 680 44 49 683 685
* 81 8
* 81 1
+ 117 688
= 687 689
all 690
spec 59 5 180
spec 691 1 692
spec 57 81 693
subst 677 678 581 686 694
refl 627
law 696
subst 676 625 581 695 697
subst 631 632 583 674 698
* 577 1
+ 55 644
= 700 701
* 104 1
+ 688 44
= 703 704
all 705
spec 65 5 180
spec 706 141 707
spec 702 575 708
subst 580 627 583 699 709
subst 580 583 569 624 710
* 574 82
* 577 556
= 713 700
spec 419 1 420
refl 712
law 716
subst 714 82 575 715 717
* 1 556
= 571 719
+ 162 1
+ 1 162
= 721 722
spec 15 141 180
spec 723 5 724
refl 570
law 726
subst 720 540 574 725 727
subst 573 712 576 718 728
subst 573 576 569 711 729
subst 572 570 569 730 727
+ 565 214
+ 49 732
+ 566 733
+ 586 219
+ 584 735
+ 587 736
= 737 1
+ 566 732
+ 49 739
+ 587 735
+ 584 741
= 742 595
= 741 1
+ 566 214
+ 565 745
+ 587 219
+ 586 747
= 748 597
+ 587 1
+ 1 587
= 750 751
spec 15 566 180
spec 752 214 753
refl 746
law 755
subst 749 745 567 754 756
+ 587 597
+ 586 750
= 758 759
* 141 346
+ 761 8
+ 761 1
+ 5 763
= 762 764
all 765
spec 34 566 180
spec 766 565 767
spec 760 214 768
subst 744 746 568 757 769
refl 740
law 771
subst 743 739 568 770 772
+ 587 595
+ 584 750
= 774 775
spec 766 49 767
spec 776 732 777
subst 738 740 569 773 778
* 540 1
+ 214 780
+ 566 781
+ 587 551
= 783 750
= 551 1
+ 49 565
+ 214 786
+ 584 586
+ 219 788
= 789 1
+ 214 565
+ 49 791
+ 219 586
+ 584 793
= 794 595
spec 222 565 223
refl 792
law 797
subst 795 791 732 796 798
+ 219 595
= 800 613
spec 605 49 606
spec 801 565 802
subst 790 792 733 799 803
= 551 220
= 550 1
* 574 1
* 577 5
= 808 1
+ 44 636
+ 54 638
= 811 1
+ 49 636
+ 584 638
= 814 595
refl 813
law 816
subst 815 636 565 654 817
+ 1 638
= 811 819
refl 810
law 821
subst 820 44 49 683 822
subst 812 813 786 818 823
spec 702 1 708
subst 809 810 786 824 825
= 550 49
refl 780
law 828
subst 827 540 574 725 829
subst 806 807 786 826 830
refl 781
law 832
subst 805 780 786 831 833
subst 785 787 733 804 834
refl 782
law 836
subst 784 781 733 835 837
+ 1 551
= 552 839
+ 142 781
refl 841
law 842
subst 840 142 566 648 843
subst 564 782 734 838 844
subst 564 734 569 779 845
subst 564 569 570 731 846
subst 554 82 17 563 847
subst 539 540 96 549 848
mp 534 535 849
intro 850
mp 531 180 851
intro 852
gen 853
mp 85 180 854
intro 855
dne 856
mp 527 180 857
intro 858
gen 859
mp 100 180 860
intro 861
dne 862
intro 863
intro 864
gen 865
gen 866
gen 867
gen 868
mp 127 523 869
intro 870
+ 141 81
+ 872 1
= 873 102
imp 874 68
all 875
imp 876 68
+ 162 96
+ 878 1
= 879 872
imp 880 68
all 881
imp 882 68
+ 872 8
= 884 102
spec 881 8 180
+ 878 18
= 887 575
+ 542 1
= 887 889
= 887 1
+ 81 141
+ 5 892
+ 1 893
+ 540 82
+ 542 556
= 1 896
= 896 1
+ 574 575
+ 577 578
= 900 1
+ 1 892
+ 5 902
+ 81 8
+ 5 82
= 904 905
all 906
spec 34 5 180
spec 907 1 908
spec 32 892 909
+ 141 575
+ 5 911
+ 162 578
+ 17 913
= 914 25
= 913 1
+ 1 872
+ 5 878
= 918 8
spec 723 81 724
refl 917
law 921
subst 919 872 892 920 922
+ 162 8
+ 5 721
= 924 925
+ 346 8
+ 346 1
+ 5 928
= 927 929
all 930
spec 34 141 180
spec 931 1 932
spec 926 81 933
subst 916 917 902 923 934
refl 912
law 936
subst 915 911 902 935 937
+ 577 1
+ 17 721
= 939 940
+ 104 1
= 942 904
all 943
spec 23 5 180
spec 944 141 945
spec 941 575 946
subst 901 912 903 938 947
subst 901 903 894 910 948
+ 574 82
+ 577 556
= 951 939
refl 950
law 953
subst 952 82 575 715 954
+ 1 556
= 896 956
refl 895
law 958
subst 957 540 574 725 959
subst 898 950 899 955 960
subst 898 899 894 949 961
subst 897 895 894 962 959
+ 892 13
+ 96 162
+ 5 17
+ 965 966
= 967 1
+ 1 574
+ 81 969
+ 5 577
+ 96 971
= 972 1
+ 81 574
+ 1 974
+ 96 577
+ 5 976
= 977 8
+ 96 25
+ 17 97
= 979 980
+ 141 8
+ 141 1
+ 5 983
= 982 984
all 985
spec 34 81 180
spec 986 5 987
spec 981 141 988
refl 975
law 990
subst 978 974 893 989 991
+ 96 8
+ 5 97
= 993 994
spec 986 1 987
spec 995 574 996
subst 973 975 894 992 997
+ 141 13
+ 81 999
+ 162 966
+ 96 1001
= 1002 97
= 1001 1
+ 1 540
+ 5 542
= 1006 8
refl 1005
law 1008
subst 1007 540 574 725 1009
spec 926 5 933
subst 1004 1005 969 1010 1011
refl 1000
law 1013
subst 1003 999 969 1012 1014
+ 965 1
+ 96 721
= 1016 1017
+ 540 1
= 1019 982
all 1020
spec 23 81 180
spec 1021 141 1022
spec 1018 13 1023
subst 968 1000 970 1015 1024
subst 968 970 894 998 1025
+ 892 8
+ 965 18
= 1028 1016
= 25 449
spec 15 5 180
spec 1030 1 1031
refl 1027
law 1033
subst 1029 8 13 1032 1034
+ 1 18
= 887 1036
refl 884
law 1038
subst 1037 872 892 920 1039
subst 891 1027 964 1035 1040
subst 891 964 894 1026 1041
subst 891 894 895 963 1042
subst 890 82 17 563 1043
subst 888 540 96 549 1044
mp 885 886 1045
intro 1046
mp 883 180 1047
intro 1048
gen 1049
mp 85 180 1050
intro 1051
dne 1052
mp 877 180 1053
intro 1054
gen 1055
mp 100 180 1056
intro 1057
dne 1058
intro 1059
intro 1060
gen 1061
gen 1062
gen 1063
gen 1064
mp 114 871 1065
intro 1066
= 97 17
imp 1068 68
all 1069
imp 1070 68
= 983 81
imp 1072 68
all 1073
imp 1074 68
= 993 17
spec 1073 8 180
+ 141 18
= 1078 1
= 1078 13
= 1 96
+ 141 17
= 1 1082
refl 556
law 1084
subst 1083 556 81 180 1085
refl 81
law 1087
subst 1081 81 556 1086 1088
+ 1 578
+ 556 1
+ 1082 5
= 1 1092
= 1092 1
+ 578 1
+ 17 141
+ 1096 5
= 1097 1
+ 5 418
spec 32 96 909
+ 17 540
= 1101 25
+ 1 141
= 983 1103
spec 15 96 180
spec 1104 1 1105
refl 994
law 1107
subst 1102 97 418 1106 1108
+ 1096 1
+ 17 983
= 1110 1111
spec 944 96 945
spec 1112 1 1113
subst 1098 994 1099 1109 1114
subst 1098 1099 1090 1100 1115
= 1092 13
spec 1104 5 1105
refl 1091
law 1119
subst 1117 556 578 1118 1120
subst 1094 1095 1090 1116 1121
subst 1093 1091 1090 1122 1120
+ 96 13
+ 141 966
= 1125 1
+ 5 1082
= 1127 8
refl 956
law 1129
subst 1128 556 578 1118 1130
all 926
spec 34 96 180
spec 1132 1 1133
spec 985 5 1134
subst 1126 956 1090 1131 1135
= 1078 983
refl 993
law 1138
subst 1137 8 13 1032 1139
subst 1079 1124 1090 1136 1140
subst 1079 1090 1091 1123 1141
subst 1080 556 81 1089 1142
subst 1079 82 17 563 1143
mp 1076 1077 1144
intro 1145
mp 1075 180 1146
intro 1147
gen 1148
mp 85 180 1149
intro 1150
dne 1151
mp 1071 180 1152
intro 1153
gen 1154
mp 85 180 1155
intro 1156
dne 1157
intro 1158
intro 1159
gen 1160
gen 1161
gen 1162
mp 95 1067 1163
intro 1164
+ 5 0
= 1166 1
spec 75 0 180
+ 17 0
= 1169 1
add0 5
law 1171
subst 1170 5 1 180 1172
mp 1167 1168 1173
intro 1174
intro 1175
gen 1176
gen 1177
mp 80 1165 1178
intro 1179
+ 1 0
= 1181 1
spec 69 0 180
add0 1
law 1184
mp 1182 1183 1185
intro 1186
gen 1187
mp 72 1180 1188
intro 1189
+ 81 17
* 1191 5
= 1192 1
* 1 18
* 5 1191
= 1195 1
+ 414 49
+ 214 584
= 1198 1
+ 55 49
+ 117 584
+ 117 1
= 1201 1202
spec 51 1 180
spec 50 5 1204
refl 1200
law 1206
subst 1203 49 44 1205 1207
+ 1 584
= 1198 1209
spec 50 17 1204
refl 1197
law 1212
subst 1210 414 55 1211 1213
subst 1199 1200 62 1208 1214
* 5 82
+ 214 44
= 1216 1217
spec 59 1 180
spec 58 17 1219
spec 1218 5 1220
subst 1196 1197 62 1215 1221
* 1191 1
* 1 1191
= 1223 1224
spec 51 18 180
spec 1225 1 1226
subst 1193 1194 62 1222 1227
gen 1228
gen 1229
gen 1230
mp 66 1190 1231
intro 1232
+ 5 245
* 17 1234
* 17 245
+ 54 1236
= 1235 1237
imp 57 1238
all 1239
* 5 1181
* 5 0
+ 44 1242
= 1241 1243
ind 57
* 17 1166
= 1246 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1250 1251
* 17 0
= 1 1253
mul0 5
law 1255
refl 1242
law 1257
subst 1254 1242 0 1256 1258
refl 1249
law 1260
subst 1252 0 1242 1259 1261
= 1 1250
add0 44
law 1264
subst 1263 1249 44 1265 1261
subst 1248 1249 1243 1262 1266
= 1246 55
refl 1241
law 1269
subst 1268 1181 1 1185 1270
subst 1247 44 1243 1267 1271
mp 1244 1245 1272
+ 17 6
* 81 1274
= 1275 1
* 17 9
s 18
* 81 1278
= 1279 1
+ 53 17
* 81 18
+ 1282 81
= 1283 1
+ 56 17
* 81 17
+ 1286 117
+ 1287 81
= 1288 1
+ 55 17
+ 54 1290
+ 117 81
+ 1286 1292
+ 1286 1
= 1293 1294
* 81 6
= 1 1296
mulS 17 1
law 1298
refl 1236
law 1300
subst 1297 1236 1290 1299 1301
refl 1291
law 1303
subst 1295 1290 1236 1302 1304
+ 1287 1
+ 1286 1202
= 1306 1307
* 96 81
+ 1309 5
+ 1310 1
+ 1309 8
= 1311 1312
all 1313
spec 23 54 180
spec 1314 55 1315
spec 1308 17 1316
subst 1289 1291 1237 1305 1317
= 1283 575
refl 1281
law 1320
subst 1319 53 56 180 1321
subst 1284 1285 1237 1318 1322
mulS 17 8
law 1324
subst 1280 1281 1237 1323 1325
= 1275 688
addS 5 1
law 1328
refl 1235
law 1330
subst 1327 1234 9 1329 1331
subst 1276 1277 1237 1326 1332
intro 1333
gen 1334
mp 1240 1273 1335
gen 1336
gen 1337
mp 60 1233 1338
intro 1339
* 5 245
* 245 5
= 1341 1342
imp 50 1343
all 1344
* 1 0
= 1346 36
ind 50
= 1242 1
* 0 5
= 1 1350
spec 37 1 180
refl 36
law 1353
subst 1351 36 0 1352 1354
mul0 1
law 1356
subst 1349 0 36 1355 1357
mp 1347 1348 1358
* 17 6
= 1360 1
+ 44 5
+ 54 17
= 1363 1
+ 49 5
* 6 17
= 1 1366
spec 47 1 180
spec 46 5 1368
refl 1342
law 1370
subst 1367 1342 1365 1369 1371
= 1363 449
refl 1362
law 1374
subst 1373 44 49 180 1375
subst 1364 1365 1342 1372 1376
mulS 5 1
law 1378
subst 1361 1362 1342 1377 1379
intro 1380
gen 1381
mp 1345 1359 1382
gen 1383
mp 52 1340 1384
intro 1385
* 6 245
+ 1341 245
= 1387 1388
imp 46 1389
all 1390
* 245 0
+ 1346 0
= 1392 1393
ind 46
* 6 0
= 1396 1
= 0 1
+ 1242 0
= 1 1399
add0 1346
law 1401
refl 1393
law 1403
subst 1400 1393 1346 1402 1404
= 1 1242
refl 1346
law 1407
subst 1406 1346 0 1357 1408
subst 1398 1346 1393 1405 1409
mul0 245
law 1411
subst 1397 0 1393 1410 1412
mp 1394 1395 1413
s 17
* 1415 6
= 1416 1
+ 43 6
* 1415 5
+ 1419 1415
= 1420 1
+ 45 6
+ 54 5
+ 1423 1415
= 1424 1
+ 45 5
s 1426
+ 1423 17
s 1428
= 1429 1
+ 1362 1
s 1431
+ 1363 5
s 1433
= 1434 1
+ 1362 245
+ 1363 6
+ 1 6
= 1437 1438
= 1 1360
refl 1341
law 1441
subst 1440 1341 1362 1379 1442
refl 1436
law 1444
subst 1439 1362 1341 1443 1445
= 1 1437
addS 1362 1
law 1448
subst 1447 1436 1432 1449 1445
subst 1435 1436 1388 1446 1450
= 1429 245
+ 1423 1
+ 1251 5
= 1453 1454
+ 1286 5
+ 1456 1
+ 1294 5
= 1457 1458
all 1459
spec 29 44 180
spec 1460 1 1461
spec 1455 5 1462
refl 1427
law 1464
subst 1452 1426 1431 1463 1465
subst 1430 1432 1388 1451 1466
addS 45 5
law 1468
subst 1425 1427 1388 1467 1469
+ 1 1415
= 1420 1471
refl 1418
law 1473
subst 1472 43 45 180 1474
subst 1421 1422 1388 1470 1475
mulS 6 1
law 1477
subst 1417 1418 1388 1476 1478
intro 1479
gen 1480
mp 1391 1414 1481
gen 1482
mp 48 1386 1483
intro 1484
* 39 245
= 1486 245
imp 41 1487
all 1488
* 39 0
= 1490 0
ind 41
mul0 39
law 1493
mp 1491 1492 1494
* 39 6
= 1496 1
+ 40 39
+ 384 39
= 1499 1
+ 40 0
s 1501
+ 384 0
s 1503
= 1504 1
s 40
s 384
= 1507 245
refl 1506
law 1509
subst 1508 40 1 180 1510
= 1504 245
add0 40
law 1513
refl 1502
law 1515
subst 1512 1501 40 1514 1516
subst 1505 1506 245 1511 1517
addS 40 0
law 1519
subst 1500 1502 245 1518 1520
mulS 39 1
law 1522
subst 1497 1498 245 1521 1523
intro 1524
gen 1525
mp 1489 1495 1526
mp 42 1485 1527
intro 1528
* 0 245
= 1530 0
imp 37 1531
all 1532
* 0 0
= 1534 0
ind 37
mul0 0
law 1537
mp 1535 1536 1538
* 0 6
= 1540 1
+ 36 0
+ 1350 0
= 1543 1
add0 36
law 1545
subst 1544 36 0 180 1546
mulS 0 1
law 1548
subst 1541 1542 0 1547 1549
intro 1550
gen 1551
mp 1533 1539 1552
mp 38 1529 1553
intro 1554
+ 81 18
= 1556 1
+ 1191 5
= 1558 1
+ 966 1
+ 17 81
+ 1561 1
+ 17 82
= 1562 1563
spec 944 17 945
spec 1564 1 1565
= 1558 13
= 82 575
spec 15 17 180
spec 1568 5 1569
refl 19
law 1571
subst 1567 18 966 1570 1572
subst 1559 1560 31 1566 1573
= 1 1558
+ 1191 1
+ 81 25
= 1576 1577
= 1091 993
all 1579
spec 23 17 180
spec 1580 5 1581
spec 1578 1 1582
subst 1575 19 20 1583 1572
subst 1557 19 31 1574 1584
gen 1585
gen 1586
gen 1587
mp 35 1555 1588
intro 1589
+ 17 13
+ 104 17
= 1 1592
spec 1580 1 1581
spec 943 5 1594
refl 26
law 1596
subst 1593 26 1591 1595 1597
= 1556 82
refl 20
law 1600
subst 1599 8 13 1032 1601
subst 1557 1591 26 1598 1602
subst 1559 20 26 1603 1583
gen 1604
gen 1605
gen 1606
mp 30 1590 1607
intro 1608
+ 18 245
+ 17 1234
= 1610 1611
imp 21 1612
all 1613
+ 8 0
+ 5 1181
= 1615 1616
ind 21
+ 18 0
= 1619 1
= 18 25
= 1 1166
refl 1181
law 1623
subst 1622 1181 1 1185 1624
refl 8
law 1626
subst 1621 1 1181 1625 1627
add0 8
law 1629
subst 1620 8 1616 1628 1630
mp 1617 1618 1631
+ 1191 6
= 1633 1
s 19
s 1558
= 1636 1
s 20
s 1556
= 1639 1
+ 17 9
+ 81 1278
= 1642 82
= 1 1274
refl 1234
law 1645
subst 1644 1234 9 1329 1646
refl 1641
law 1648
subst 1643 9 1234 1647 1649
= 1 1642
addS 17 8
law 1652
subst 1651 1641 1638 1653 1649
subst 1640 1641 1611 1650 1654
= 1636 245
refl 1635
law 1657
subst 1656 19 20 180 1658
subst 1637 1638 1611 1655 1659
addS 18 1
law 1661
subst 1634 1635 1611 1660 1662
intro 1663
gen 1664
mp 1614 1632 1665
gen 1666
gen 1667
mp 24 1609 1668
intro 1669
+ 245 5
= 1234 1671
imp 14 1672
all 1673
= 1181 2
ind 14
+ 0 5
= 1 1677
spec 3 1 180
refl 2
law 1680
subst 1678 2 1 1679 1681
subst 1167 1 2 1682 1185
mp 1675 1676 1683
= 1274 1
= 1278 1
s 13
+ 6 17
= 1 1688
spec 11 1 180
spec 10 5 1690
refl 1671
law 1692
subst 1689 1671 1687 1691 1693
= 1278 245
refl 9
law 1696
subst 1695 8 13 180 1697
subst 1686 1687 1671 1694 1698
subst 1685 9 1671 1699 1329
intro 1700
gen 1701
mp 1674 1684 1702
gen 1703
mp 16 1670 1704
intro 1705
+ 6 245
s 1234
= 1707 1708
imp 10 1709
all 1710
+ 245 0
s 1181
= 1712 1713
ind 10
+ 6 0
= 1716 1
= 6 245
refl 245
law 1719
subst 1718 1 1181 1625 1720
add0 245
law 1722
subst 1717 245 1713 1721 1723
mp 1714 1715 1724
+ 1415 6
= 1726 1
s 7
+ 1415 5
s 1729
= 1730 1
s 9
s 1278
= 1733 245
refl 1732
law 1735
subst 1734 9 1234 1647 1736
= 1730 245
refl 1728
law 1739
subst 1738 7 9 180 1740
subst 1731 1732 1708 1737 1741
addS 6 1
law 1743
subst 1727 1728 1708 1742 1744
intro 1745
gen 1746
mp 1711 1725 1747
gen 1748
mp 12 1706 1749
intro 1750
+ 0 245
= 1752 245
imp 3 1753
all 1754
+ 0 0
= 1756 0
ind 3
add0 0
law 1759
mp 1757 1758 1760
+ 0 6
= 1762 1
s 2
s 1677
= 1765 245
refl 1764
law 1767
subst 1766 2 1 180 1768
addS 0 1
law 1770
subst 1763 1764 245 1769 1771
intro 1772
gen 1773
mp 1755 1761 1774
mp 4 1751 1775"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 * n2)) + n4) = (n1 * n3)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n0 * n2)) + n4) = (n1 * n3)))))))))) :=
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
