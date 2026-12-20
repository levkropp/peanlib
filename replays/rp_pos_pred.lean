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
s 2
= 4 10
imp 11 6
all 12
imp 13 6
imp 9 14
all 15"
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
= 5 1
= 25 5
bot
imp 89 90
all 91
imp 92 90
imp 88 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 90
all 100
imp 101 90
= 98 5
imp 103 90
all 104
imp 105 90
imp 93 106
imp 102 107
all 108
all 109
all 110
= 7 5
imp 112 90
all 113
imp 114 90
imp 115 90
all 116
s 17
+ 118 1
= 119 5
imp 120 90
all 121
imp 122 90
imp 88 90
imp 123 124
all 125
all 126
= 1 0
imp 128 90
s 1
= 5 130
imp 131 90
all 132
imp 133 90
imp 129 134
all 135
hyp
spec 135 1 137
= 0 1
+ 51 1
= 140 5
imp 141 90
all 142
imp 143 90
imp 139 90
imp 144 145
spec 126 0 137
spec 146 1 147
mp 144 148 137
= 1 5
refl 1
law 151
subst 150 1 0 137 152
mp 139 149 153
intro 154
mp 129 138 155
intro 156
gen 157
intro 158
= 130 0
imp 160 90
= 6 130
imp 162 90
all 163
imp 164 90
imp 161 165
imp 135 166
all 167
= 0 0
imp 169 90
= 0 130
imp 171 90
all 172
imp 173 90
imp 170 174
ind 135
refl 0
law 177
mp 169 137 178
intro 179
dne 180
intro 181
mp 175 176 182
= 130 130
spec 163 1 137
refl 130
law 186
mp 184 185 187
intro 188
intro 189
intro 190
gen 191
mp 168 183 192
mp 136 159 193
intro 194
= 119 17
imp 196 90
all 197
imp 198 90
spec 116 5 137
= 8 17
imp 201 90
all 202
imp 203 90
s 97
+ 205 1
= 206 17
imp 207 90
all 208
imp 209 90
= 206 5
imp 211 90
all 212
imp 213 90
imp 93 214
imp 210 215
v n4
s 217
+ 218 1
= 219 17
imp 220 90
all 221
imp 222 90
= 219 5
imp 224 90
all 225
imp 226 90
imp 93 227
imp 223 228
all 229
spec 110 6 137
spec 230 1 231
spec 216 5 232
mp 123 233 137
spec 95 1 137
spec 94 5 235
= 1 17
refl 5
law 238
subst 237 5 1 137 239
mp 150 236 240
mp 204 234 241
mp 199 200 242
intro 243
intro 244
gen 245
gen 246
mp 127 195 247
intro 248
nz 1
law 250
+ 5 130
+ 5 0
= 252 253
+ 1 6
+ 1 0
= 255 256
= 6 0
imp 257 258
+ 1 118
= 260 13
= 118 5
imp 261 262
all 263
spec 46 130 137
spec 264 0 265
spec 259 5 266
+ 17 6
= 268 1
+ 118 5
= 270 1
+ 17 0
= 1 272
add0 5
law 274
refl 253
law 276
subst 273 253 5 275 277
subst 271 5 253 278 137
+ 51 13
= 1 270
+ 51 5
+ 282 1
+ 51 17
+ 284 5
= 285 1
+ 51 8
+ 51 18
= 288 140
= 25 42
spec 15 5 137
spec 290 1 291
refl 287
law 293
subst 289 8 13 292 294
+ 284 1
+ 51 25
= 296 297
= 283 287
all 299
spec 23 51 137
spec 300 5 301
spec 298 1 302
subst 286 287 280 295 303
= 270 13
= 118 1
+ 5 51
spec 290 51 291
+ 17 51
= 1 309
= 309 1
s 253
s 272
= 313 130
refl 312
law 315
subst 314 253 5 275 316
addS 5 0
law 318
subst 311 312 6 317 319
refl 307
law 321
subst 310 307 6 320 322
subst 306 307 282 308 323
refl 7
law 325
subst 305 6 282 324 326
subst 271 283 280 304 327
subst 281 7 280 328 326
+ 5 140
+ 17 282
= 331 1
+ 17 140
= 333 297
+ 97 8
+ 5 98
= 335 336
all 337
spec 34 5 137
spec 338 51 339
spec 334 1 340
subst 332 287 280 295 341
= 268 25
= 6 1
+ 1 51
spec 15 1 137
spec 14 51 346
= 1 307
= 307 1
s 256
= 312 130
add0 1
law 352
refl 350
law 354
subst 351 256 1 353 355
addS 1 0
law 357
subst 349 350 130 356 358
refl 345
law 360
subst 348 345 130 359 361
subst 344 345 140 347 362
refl 252
law 364
subst 343 130 140 363 365
subst 269 330 280 342 366
subst 269 280 7 329 367
subst 269 7 253 279 368
mp 254 267 369
mp 160 251 370
mp 90 137 371
intro 372
gen 373
mp 114 137 374
intro 375
dne 376
intro 377
gen 378
mp 117 249 379
intro 380
+ 217 1
= 382 17
imp 383 90
all 384
imp 385 90
v n5
+ 387 1
= 388 97
imp 389 90
all 390
imp 391 90
+ 217 8
= 393 17
spec 390 8 137
+ 387 18
= 396 1
= 1 97
+ 217 5
= 1 399
refl 98
law 401
subst 400 98 17 137 402
refl 17
law 404
subst 398 17 98 403 405
= 396 13
= 1 217
+ 387 17
= 1 409
refl 399
law 411
subst 410 399 97 137 412
refl 97
law 414
subst 408 97 399 413 415
+ 5 217
+ 1 417
+ 399 1
+ 409 5
= 1 420
= 420 1
+ 417 1
+ 17 387
+ 424 5
= 425 1
+ 1 217
+ 5 427
spec 338 1 339
spec 32 217 429
+ 5 382
+ 387 5
+ 17 432
= 433 25
+ 1 387
= 388 435
spec 15 217 137
spec 436 1 437
refl 431
law 439
subst 434 382 427 438 440
+ 424 1
+ 17 388
= 442 443
+ 97 5
+ 445 1
= 446 335
all 447
spec 23 5 137
spec 448 217 449
spec 444 1 450
subst 426 431 428 441 451
subst 426 428 418 430 452
= 420 13
spec 436 5 437
refl 419
law 456
subst 454 399 417 455 457
subst 422 423 418 453 458
subst 421 419 418 459 457
+ 217 13
+ 5 17
+ 387 462
= 463 1
+ 1 399
+ 5 409
= 466 8
refl 465
law 468
subst 467 399 417 455 469
+ 387 8
+ 5 388
= 471 472
v n6
+ 474 8
+ 474 1
+ 5 476
= 475 477
all 478
spec 34 217 137
spec 479 1 480
spec 473 5 481
subst 464 465 418 470 482
= 396 388
refl 393
law 485
subst 484 8 13 292 486
subst 397 461 418 483 487
subst 397 418 419 460 488
subst 407 399 97 416 489
subst 397 98 17 406 490
mp 394 395 491
intro 492
mp 392 137 493
intro 494
gen 495
mp 101 137 496
intro 497
dne 498
mp 386 137 499
intro 500
gen 501
mp 101 137 502
intro 503
dne 504
intro 505
intro 506
gen 507
gen 508
gen 509
mp 111 381 510
intro 511
= 253 1
spec 91 0 137
= 272 1
subst 515 5 1 137 275
mp 513 514 516
intro 517
intro 518
gen 519
gen 520
mp 96 512 521
intro 522
* 69 130
* 5 130
* 17 525
= 524 526
imp 84 527
all 528
* 59 0
* 1 0
* 5 531
= 530 532
ind 84
* 69 0
= 535 1
* 5 0
* 17 0
= 538 70
= 1 537
mul0 1
law 541
refl 531
law 543
subst 540 531 0 542 544
refl 537
law 546
subst 539 0 531 545 547
= 1 538
mul0 5
law 550
subst 549 537 0 551 547
subst 139 537 532 548 552
mul0 59
law 554
subst 536 0 532 553 555
mp 533 534 556
* 97 17
* 558 6
= 559 1
+ 82 69
* 558 5
+ 562 558
= 563 1
+ 83 69
* 97 69
+ 566 558
= 567 1
+ 59 5
* 17 569
+ 69 17
* 97 571
* 97 1
= 572 573
* 17 6
= 1 575
mulS 5 1
law 577
refl 525
law 579
subst 576 525 569 578 580
refl 570
law 582
subst 574 569 525 581 583
= 1 572
+ 69 1
* 97 586
+ 566 573
= 587 588
* 217 8
* 217 5
* 217 1
+ 591 592
= 590 593
all 594
spec 74 17 137
spec 595 59 596
spec 589 5 597
subst 585 570 565 598 583
subst 568 570 526 584 599
+ 1 558
= 563 601
refl 561
law 603
subst 602 82 83 137 604
subst 564 565 526 600 605
mulS 69 1
law 607
subst 560 561 526 606 608
intro 609
gen 610
mp 529 557 611
gen 612
gen 613
mp 87 523 614
intro 615
+ 97 17
* 617 5
= 618 1
* 1 18
* 5 617
= 621 1
* 1 17
+ 623 64
* 5 97
* 5 17
+ 625 626
= 627 1
+ 70 64
* 97 5
+ 630 626
+ 630 1
= 631 632
spec 66 1 137
spec 65 5 634
refl 629
law 636
subst 633 64 59 635 637
+ 1 626
= 627 639
spec 65 17 634
refl 624
law 642
subst 640 623 70 641 643
subst 628 629 77 638 644
* 5 98
+ 625 59
= 646 647
spec 74 1 137
spec 73 17 649
spec 648 5 650
subst 622 624 77 645 651
* 617 1
* 1 617
= 653 654
spec 66 18 137
spec 655 1 656
subst 619 620 77 652 657
gen 658
gen 659
gen 660
mp 81 616 661
intro 662
* 17 252
* 17 130
+ 69 665
= 664 666
imp 72 667
all 668
* 5 256
+ 59 537
= 670 671
ind 72
* 17 253
= 674 1
= 69 1
+ 59 0
+ 69 0
= 678 586
refl 677
law 680
subst 679 0 537 552 681
= 1 678
add0 59
law 684
subst 683 677 59 685 681
subst 676 677 671 682 686
= 674 70
refl 670
law 689
subst 688 256 1 353 690
subst 675 59 671 687 691
mp 672 673 692
* 97 268
= 694 1
* 17 9
s 18
* 97 697
= 698 1
+ 68 17
* 97 18
+ 701 97
= 702 1
+ 71 17
+ 558 630
+ 705 97
= 706 1
+ 70 17
+ 69 708
+ 630 97
+ 558 710
+ 558 1
= 711 712
* 97 6
= 1 714
mulS 17 1
law 716
refl 665
law 718
subst 715 665 708 717 719
refl 709
law 721
subst 713 708 665 720 722
+ 705 1
+ 558 632
= 724 725
* 217 97
+ 727 5
+ 728 1
+ 727 8
= 729 730
all 731
spec 23 69 137
spec 732 70 733
spec 726 17 734
subst 707 709 666 723 735
+ 1 97
= 702 737
refl 700
law 739
subst 738 68 71 137 740
subst 703 704 666 736 741
mulS 17 8
law 743
subst 699 700 666 742 744
= 694 573
addS 5 1
law 747
refl 664
law 749
subst 746 252 9 748 750
subst 695 696 666 745 751
intro 752
gen 753
mp 669 693 754
gen 755
gen 756
mp 75 663 757
intro 758
* 130 5
= 525 760
imp 65 761
all 762
= 531 48
ind 65
= 537 1
* 0 5
= 1 767
spec 49 1 137
refl 48
law 770
subst 768 48 0 769 771
subst 766 0 48 772 542
mp 764 765 773
= 575 1
= 571 1
+ 64 5
* 6 17
= 1 778
spec 62 1 137
spec 61 5 780
refl 760
law 782
subst 779 760 777 781 783
= 571 42
refl 569
law 786
subst 785 59 64 137 787
subst 776 777 760 784 788
subst 775 569 760 789 578
intro 790
gen 791
mp 763 774 792
gen 793
mp 67 759 794
intro 795
* 6 130
+ 525 130
= 797 798
imp 61 799
all 800
* 130 0
+ 531 0
= 802 803
ind 61
* 6 0
= 806 1
+ 537 0
= 1 808
add0 531
law 810
refl 803
law 812
subst 809 803 531 811 813
subst 139 531 803 814 545
mul0 130
law 816
subst 807 0 803 815 817
mp 804 805 818
* 118 6
= 820 1
+ 58 6
* 118 5
+ 823 118
= 824 1
+ 60 6
+ 69 5
+ 827 118
= 828 1
+ 60 5
s 830
+ 827 17
s 832
= 833 1
+ 569 1
s 835
+ 571 5
s 837
= 838 1
+ 569 130
+ 571 6
= 841 255
refl 840
law 843
subst 842 569 525 581 844
= 1 841
addS 569 1
law 847
subst 846 840 836 848 844
subst 839 840 798 845 849
= 833 130
+ 827 1
+ 586 5
= 852 853
+ 558 5
+ 855 1
+ 712 5
= 856 857
all 858
spec 29 59 137
spec 859 1 860
spec 854 5 861
refl 831
law 863
subst 851 830 835 862 864
subst 834 836 798 850 865
addS 60 5
law 867
subst 829 831 798 866 868
= 824 260
refl 822
law 871
subst 870 58 60 137 872
subst 825 826 798 869 873
mulS 6 1
law 875
subst 821 822 798 874 876
intro 877
gen 878
mp 801 819 879
gen 880
mp 63 796 881
intro 882
* 51 130
= 884 130
imp 56 885
all 886
* 51 0
= 888 0
ind 56
mul0 51
law 891
mp 889 890 892
* 51 6
= 894 1
+ 55 51
* 51 5
+ 897 51
= 898 1
+ 55 0
s 900
+ 897 0
s 902
= 903 1
s 55
s 897
= 906 130
refl 905
law 908
subst 907 55 1 137 909
= 903 130
add0 55
law 912
refl 901
law 914
subst 911 900 55 913 915
subst 904 905 130 910 916
addS 55 0
law 918
subst 899 901 130 917 919
mulS 51 1
law 921
subst 895 896 130 920 922
intro 923
gen 924
mp 887 893 925
mp 57 883 926
intro 927
* 5 51
= 929 1
+ 531 1
+ 537 5
= 932 1
spec 3 1 137
= 932 13
refl 931
law 936
subst 935 531 0 542 937
subst 933 2 1 934 938
mulS 1 0
law 940
subst 930 931 1 939 941
gen 942
mp 54 928 943
intro 944
* 0 130
= 946 0
imp 49 947
all 948
* 0 0
= 950 0
ind 49
mul0 0
law 953
mp 951 952 954
* 0 6
= 956 1
+ 48 0
+ 767 0
= 959 1
add0 48
law 961
subst 960 48 0 137 962
mulS 0 1
law 964
subst 957 958 0 963 965
intro 966
gen 967
mp 949 955 968
mp 50 945 969
intro 970
= 98 25
= 97 17
imp 972 973
= 382 8
= 217 5
imp 975 976
all 977
spec 40 17 137
spec 978 5 979
spec 974 1 980
= 445 1
+ 5 97
= 983 1
spec 14 5 346
subst 984 13 8 985 137
= 98 737
spec 15 17 137
spec 987 1 988
subst 982 42 8 986 989
mp 36 981 990
intro 991
gen 992
gen 993
gen 994
mp 47 971 995
intro 996
+ 17 130
= 998 252
imp 999 37
imp 38 1000
all 1001
= 253 256
imp 1003 88
ind 38
= 17 1
subst 515 256 1 353 137
subst 1006 253 1 1007 278
intro 1008
mp 1004 1005 1009
s 25
= 1011 9
inj 25 8
law 1013
s 445
= 1015 1
+ 97 6
= 1017 1
subst 1018 252 9 748 137
= 1 1017
addS 17 1
law 1021
refl 998
law 1023
subst 1020 998 1011 1022 1024
subst 1016 998 9 1019 1025
mp 1012 1014 1026
mp 36 137 1027
intro 1028
intro 1029
gen 1030
mp 1002 1010 1031
gen 1032
gen 1033
mp 41 997 1034
intro 1035
+ 97 18
= 1037 1
+ 617 5
= 1039 1
+ 462 1
+ 17 97
+ 1042 1
+ 17 98
= 1043 1044
spec 448 17 449
spec 1045 1 1046
= 1039 13
spec 987 5 988
refl 19
law 1050
subst 1048 18 462 1049 1051
subst 1040 1041 31 1047 1052
= 1 1039
+ 617 1
+ 97 25
= 1055 1056
= 419 393
all 1058
spec 23 17 137
spec 1059 5 1060
spec 1057 1 1061
subst 1054 19 20 1062 1051
subst 1038 19 31 1053 1063
gen 1064
gen 1065
gen 1066
mp 35 1036 1067
intro 1068
+ 17 13
+ 445 17
= 1 1071
spec 1059 1 1060
spec 447 5 1073
refl 26
law 1075
subst 1072 26 1070 1074 1076
= 1037 98
refl 20
law 1079
subst 1078 8 13 292 1080
subst 1038 1070 26 1077 1081
subst 1040 20 26 1082 1062
gen 1083
gen 1084
gen 1085
mp 30 1069 1086
intro 1087
+ 18 130
+ 17 252
= 1089 1090
imp 21 1091
all 1092
+ 8 0
+ 5 256
= 1094 1095
ind 21
+ 18 0
= 1098 1
= 18 25
= 1 253
refl 256
law 1102
subst 1101 256 1 353 1103
refl 8
law 1105
subst 1100 1 256 1104 1106
add0 8
law 1108
subst 1099 8 1095 1107 1109
mp 1096 1097 1110
+ 617 6
= 1112 1
s 19
s 1039
= 1115 1
s 20
s 1037
= 1118 1
+ 17 9
+ 97 697
= 1121 98
= 1 268
subst 1123 252 9 748 365
refl 1120
law 1125
subst 1122 9 252 1124 1126
= 1 1121
addS 17 8
law 1129
subst 1128 1120 1117 1130 1126
subst 1119 1120 1090 1127 1131
= 1115 130
refl 1114
law 1134
subst 1133 19 20 137 1135
subst 1116 1117 1090 1132 1136
addS 18 1
law 1138
subst 1113 1114 1090 1137 1139
intro 1140
gen 1141
mp 1093 1111 1142
gen 1143
gen 1144
mp 24 1088 1145
intro 1146
+ 130 5
= 252 1148
imp 14 1149
all 1150
= 256 2
ind 14
+ 0 5
= 1 1154
refl 2
law 1156
subst 1155 2 1 934 1157
subst 513 1 2 1158 353
mp 1152 1153 1159
= 697 1
s 13
+ 6 17
= 1 1163
spec 11 1 137
spec 10 5 1165
refl 1148
law 1167
subst 1164 1148 1162 1166 1168
= 697 130
refl 9
law 1171
subst 1170 8 13 137 1172
subst 1161 1162 1148 1169 1173
subst 269 9 1148 1174 748
intro 1175
gen 1176
mp 1151 1160 1177
gen 1178
mp 16 1147 1179
intro 1180
+ 6 130
s 252
= 1182 1183
imp 10 1184
all 1185
+ 130 0
= 1187 350
ind 10
+ 6 0
= 1190 1
subst 162 1 256 1104 187
add0 130
law 1193
subst 1191 130 350 1192 1194
mp 1188 1189 1195
+ 118 6
= 1197 1
s 7
s 270
= 1200 1
s 9
s 697
= 1203 130
refl 1202
law 1205
subst 1204 9 252 1124 1206
= 1200 130
refl 1199
law 1209
subst 1208 7 9 137 1210
subst 1201 1202 1183 1207 1211
addS 6 1
law 1213
subst 1198 1199 1183 1212 1214
intro 1215
gen 1216
mp 1186 1196 1217
gen 1218
mp 12 1181 1219
intro 1220
+ 0 130
= 1222 130
imp 3 1223
all 1224
+ 0 0
= 1226 0
ind 3
add0 0
law 1229
mp 1227 1228 1230
+ 0 6
= 1232 1
s 2
s 1154
= 1235 130
refl 1234
law 1237
subst 1236 2 1 137 1238
addS 0 1
law 1240
subst 1233 1234 130 1239 1241
intro 1242
gen 1243
mp 1225 1231 1244
mp 4 1221 1245"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((n0 = (Nat.succ n1)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (n0 = (Nat.succ n1))))) :=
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
