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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n3
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
* 5 2
+ 11 0
v n2
= 12 13
imp 14 7
all 15
imp 16 7
imp 17 7
imp 10 18
imp 19 7
imp 20 7
all 21
imp 22 7
all 23
all 24"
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
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
= 5 1
imp 104 77
= 87 5
imp 106 77
all 107
imp 108 77
imp 105 109
imp 85 110
all 111
all 112
+ 39 1
= 114 6
imp 115 77
all 116
imp 117 77
all 118
v n3
s 120
= 7 121
imp 122 77
all 123
imp 124 77
* 121 1
+ 126 5
= 127 17
imp 128 77
all 129
imp 130 77
imp 131 77
imp 125 132
imp 133 77
imp 134 77
all 135
imp 136 77
= 127 86
imp 138 77
all 139
imp 140 77
imp 141 77
imp 125 142
imp 143 77
imp 144 77
all 145
imp 146 77
imp 137 147
all 148
= 7 86
imp 150 77
all 151
imp 152 77
* 86 1
+ 154 5
= 155 0
imp 156 77
all 157
imp 158 77
imp 159 77
imp 153 160
imp 161 77
imp 162 77
all 163
imp 164 77
ind 137
+ 46 0
= 167 0
imp 168 77
all 169
imp 170 77
imp 171 77
imp 118 172
imp 173 77
hyp
spec 163 0 175
spec 118 1 175
mp 118 175 177
* 97 0
+ 179 0
= 180 0
spec 169 0 175
* 6 0
+ 183 0
= 184 1
mul0 97
law 186
add0 179
law 188
subst 185 179 0 187 189
mp 181 182 190
intro 191
mp 171 178 192
intro 193
mp 174 176 194
intro 195
mp 165 166 196
v n4
s 198
= 7 199
imp 200 77
all 201
imp 202 77
* 199 1
+ 204 5
= 205 121
imp 206 77
all 207
imp 208 77
imp 209 77
imp 203 210
imp 211 77
imp 212 77
all 213
imp 214 77
mp 131 175 175
intro 216
intro 217
mp 133 175 218
intro 219
dne 220
v n5
s 222
= 7 223
imp 224 77
all 225
imp 226 77
* 223 1
+ 228 5
= 229 199
imp 230 77
all 231
imp 232 77
imp 233 77
imp 227 234
imp 235 77
imp 236 77
all 237
imp 238 77
= 6 121
imp 240 77
s 86
+ 242 1
= 243 199
imp 244 77
all 245
imp 246 77
+ 204 86
= 248 121
imp 249 77
all 250
imp 251 77
imp 252 77
imp 247 253
imp 254 77
spec 237 6 175
= 87 199
imp 257 77
all 258
imp 259 77
+ 121 1
= 261 5
imp 262 77
all 263
imp 264 77
= 86 1
imp 266 77
s 121
+ 268 1
= 269 5
imp 270 77
all 271
imp 272 77
imp 267 273
imp 265 274
spec 112 6 175
spec 275 121 276
mp 260 277 175
mp 241 278 175
mp 247 175 279
+ 126 6
= 281 86
spec 250 1 175
* 199 5
+ 284 86
= 285 1
s 127
+ 284 17
s 288
= 289 97
refl 287
law 291
subst 290 127 17 175 292
addS 126 5
law 294
subst 286 287 86 293 295
mp 282 283 296
intro 297
mp 252 280 298
intro 299
mp 255 256 300
intro 301
mp 239 175 302
intro 303
= 114 199
imp 305 77
all 306
imp 307 77
+ 204 0
= 309 121
imp 310 77
all 311
imp 312 77
imp 313 77
imp 308 314
imp 315 77
spec 237 0 175
spec 118 120 175
mp 308 175 318
* 121 97
+ 320 0
= 321 86
spec 311 97 175
* 199 6
+ 324 0
= 325 1
+ 126 121
+ 284 199
= 328 1
+ 52 1
+ 52 86
= 330 331
= 1 199
= 1 86
refl 6
law 335
subst 334 6 121 175 336
refl 121
law 338
subst 333 121 6 337 339
+ 46 6
refl 341
law 342
subst 332 6 121 340 343
subst 329 281 86 296 344
mulS 121 1
law 346
add0 320
law 348
subst 326 320 327 347 349
subst 326 327 86 345 350
mp 322 323 351
intro 352
mp 313 319 353
intro 354
mp 316 317 355
intro 356
mp 239 175 357
intro 358
mp 241 304 359
intro 360
dne 361
mp 239 175 362
intro 363
gen 364
mp 130 221 365
intro 366
dne 367
intro 368
mp 125 175 175
intro 370
intro 371
mp 133 175 372
intro 373
dne 374
mp 125 369 375
mp 215 175 376
intro 377
gen 378
mp 136 175 379
intro 380
dne 381
intro 382
gen 383
mp 149 197 384
gen 385
intro 386
imp 80 118
spec 93 0 175
spec 388 1 389
spec 80 1 175
mp 80 390 391
gen 392
mp 119 387 393
intro 394
= 261 17
imp 396 77
all 397
imp 398 77
spec 102 1 175
mp 96 400 175
+ 199 1
= 402 120
imp 403 77
all 404
imp 405 77
spec 404 1 175
+ 199 5
= 408 1
+ 120 5
= 1 120
+ 198 17
= 1 412
refl 410
law 414
subst 413 410 17 175 415
refl 17
law 417
subst 411 17 410 416 418
+ 198 1
= 408 420
= 1 17
refl 5
law 423
subst 422 5 97 175 424
+ 1 120
+ 39 426
+ 120 97
+ 198 6
= 1 429
= 429 1
+ 120 114
+ 39 5
+ 198 433
= 434 1
+ 120 1
+ 39 436
+ 198 5
+ 39 438
= 439 114
+ 1 198
= 420 441
spec 15 120 175
spec 442 1 443
refl 437
law 445
subst 440 436 426 444 446
+ 198 114
+ 39 420
= 448 449
+ 222 8
+ 222 1
+ 5 452
= 451 453
all 454
spec 34 120 175
spec 455 39 456
spec 450 1 457
subst 435 437 427 447 458
= 429 420
= 6 1
+ 1 39
spec 15 1 175
spec 14 39 463
+ 5 39
= 1 465
= 465 1
+ 1 0
s 468
+ 5 0
s 470
= 471 97
add0 1
law 473
refl 469
law 475
subst 472 468 1 474 476
addS 1 0
law 478
subst 467 469 97 477 479
refl 462
law 481
subst 466 462 97 480 482
subst 461 462 114 464 483
refl 428
law 485
subst 460 97 114 484 486
subst 431 432 427 459 487
subst 430 428 427 488 486
+ 39 120
+ 490 1
+ 39 198
+ 492 5
= 493 1
+ 492 1
= 495 449
+ 433 1
+ 39 8
= 497 498
all 499
spec 23 39 175
spec 500 120 501
spec 496 1 502
subst 494 437 427 447 503
= 408 13
= 199 1
+ 120 39
spec 442 39 443
+ 198 39
= 1 509
= 509 1
+ 120 0
s 512
+ 198 0
s 514
= 515 97
add0 120
law 517
refl 513
law 519
subst 516 512 120 518 520
addS 120 0
law 522
subst 511 513 121 521 523
refl 507
law 525
subst 510 507 121 524 526
subst 506 507 490 508 527
refl 261
law 529
subst 505 121 490 528 530
subst 409 491 427 504 531
subst 409 427 428 489 532
subst 421 97 5 425 533
subst 409 410 17 419 534
mp 396 407 535
intro 536
mp 406 175 537
intro 538
gen 539
mp 100 401 540
intro 541
dne 542
mp 399 175 543
intro 544
= 17 5
= 120 1
= 120 436
= 1 5
refl 1
law 550
subst 549 1 0 175 551
= 1 512
+ 17 0
add0 17
law 555
refl 554
law 557
subst 553 554 17 556 558
subst 548 0 1 552 559
subst 547 25 5 175 560
mp 546 175 561
intro 562
dne 563
mp 399 175 564
intro 565
mp 96 545 566
intro 567
dne 568
mp 399 175 569
intro 570
gen 571
mp 84 175 572
intro 573
dne 574
intro 575
intro 576
gen 577
gen 578
mp 113 395 579
intro 580
= 97 0
imp 582 77
= 6 97
imp 584 77
all 585
imp 586 77
imp 583 587
imp 102 588
all 589
= 0 0
imp 591 77
= 0 97
imp 593 77
all 594
imp 595 77
imp 592 596
ind 102
refl 0
law 599
mp 591 175 600
intro 601
dne 602
intro 603
mp 597 598 604
= 97 97
spec 585 1 175
refl 97
law 608
mp 606 607 609
intro 610
intro 611
intro 612
gen 613
mp 590 605 614
mp 103 581 615
intro 616
= 261 86
imp 618 77
all 619
imp 620 77
spec 619 1 175
+ 121 5
= 623 97
= 1 410
refl 25
law 626
subst 625 25 5 175 627
subst 422 5 25 628 424
= 623 1
+ 1 17
+ 39 631
s 25
s 410
= 1 634
= 634 1
+ 631 39
+ 5 120
+ 638 39
= 639 1
+ 39 17
+ 1 641
+ 5 114
= 643 498
spec 34 1 175
spec 33 39 645
spec 644 17 646
+ 17 39
+ 1 648
+ 5 507
= 650 8
= 436 426
spec 15 17 175
spec 652 39 653
refl 649
law 655
subst 651 648 641 654 656
+ 638 1
+ 5 436
= 658 659
spec 23 1 175
spec 22 17 661
spec 660 39 662
subst 640 649 642 657 663
subst 640 642 632 647 664
s 631
= 1 639
+ 631 0
s 668
+ 638 0
s 670
= 671 97
add0 631
law 673
refl 669
law 675
subst 672 668 631 674 676
addS 631 0
law 678
subst 640 669 666 677 679
refl 637
law 681
subst 667 637 666 680 682
= 634 97
spec 652 1 653
refl 633
law 686
subst 684 25 631 685 687
subst 636 666 637 683 688
subst 636 637 632 665 689
subst 635 633 632 690 687
+ 641 1
+ 490 5
= 693 1
+ 39 25
+ 39 410
= 696 114
refl 695
law 698
subst 697 25 631 685 699
= 491 437
spec 500 17 501
spec 701 1 702
subst 694 695 632 700 703
= 623 13
= 121 1
= 1 507
= 507 1
s 554
= 513 97
refl 709
law 711
subst 710 554 17 556 712
addS 17 0
law 714
subst 708 709 86 713 715
refl 648
law 717
subst 707 648 86 716 718
subst 706 648 641 654 719
refl 87
law 721
subst 705 86 641 720 722
subst 630 692 632 704 723
subst 630 632 633 691 724
subst 624 25 5 629 725
mp 88 622 726
intro 727
mp 621 175 728
intro 729
gen 730
mp 84 175 731
intro 732
dne 733
intro 734
gen 735
gen 736
mp 94 617 737
intro 738
spec 78 1 175
spec 3 1 175
mp 3 740 741
intro 742
gen 743
mp 81 739 744
intro 745
* 57 97
* 5 97
* 17 748
= 747 749
imp 72 750
all 751
* 47 0
* 1 0
* 5 754
= 753 755
ind 72
* 57 0
= 758 1
= 0 1
* 5 0
* 17 0
= 762 58
= 1 761
mul0 1
law 765
refl 754
law 767
subst 764 754 0 766 768
refl 761
law 770
subst 763 0 754 769 771
= 1 762
mul0 5
law 774
subst 773 761 0 775 771
subst 760 761 755 772 776
mul0 47
law 778
subst 759 0 755 777 779
mp 756 757 780
* 120 17
* 782 6
= 783 1
+ 70 57
* 782 5
+ 786 782
= 787 1
+ 71 57
* 120 57
+ 790 782
= 791 1
+ 47 5
* 17 793
+ 57 17
* 120 795
* 120 1
= 796 797
* 17 6
= 1 799
mulS 5 1
law 801
refl 748
law 803
subst 800 748 793 802 804
refl 794
law 806
subst 798 793 748 805 807
= 1 796
+ 57 1
* 120 810
+ 790 797
= 811 812
* 198 8
* 198 5
* 198 1
+ 815 816
= 814 817
all 818
spec 62 17 175
spec 819 47 820
spec 813 5 821
subst 809 794 789 822 807
subst 792 794 749 808 823
+ 1 782
= 787 825
refl 785
law 827
subst 826 70 71 175 828
subst 788 789 749 824 829
mulS 57 1
law 831
subst 784 785 749 830 832
intro 833
gen 834
mp 752 781 835
gen 836
gen 837
mp 75 746 838
intro 839
+ 120 17
* 841 5
= 842 1
* 1 18
* 5 841
= 845 1
* 1 17
+ 847 52
* 5 120
* 5 17
+ 849 850
= 851 1
+ 58 52
* 120 5
+ 854 850
+ 854 1
= 855 856
spec 54 1 175
spec 53 5 858
refl 853
law 860
subst 857 52 47 859 861
+ 1 850
= 851 863
spec 53 17 858
refl 848
law 866
subst 864 847 58 865 867
subst 852 853 65 862 868
* 5 436
+ 849 47
= 870 871
spec 62 1 175
spec 61 17 873
spec 872 5 874
subst 846 848 65 869 875
* 841 1
* 1 841
= 877 878
spec 54 18 175
spec 879 1 880
subst 843 844 65 876 881
gen 882
gen 883
gen 884
mp 69 840 885
intro 886
+ 5 97
* 17 888
* 17 97
+ 57 890
= 889 891
imp 60 892
all 893
* 5 468
+ 47 761
= 895 896
ind 60
* 17 470
= 899 1
= 57 1
+ 47 0
+ 57 0
= 903 810
refl 902
law 905
subst 904 0 761 776 906
= 1 903
add0 47
law 909
subst 908 902 47 910 906
subst 901 902 896 907 911
= 899 58
refl 895
law 914
subst 913 468 1 474 915
subst 900 47 896 912 916
mp 897 898 917
+ 17 6
* 120 919
= 920 1
* 17 9
s 18
* 120 923
= 924 1
+ 56 17
* 120 18
+ 927 120
= 928 1
+ 59 17
+ 782 854
+ 931 120
= 932 1
+ 58 17
+ 57 934
+ 854 120
+ 782 936
+ 782 1
= 937 938
* 120 6
= 1 940
mulS 17 1
law 942
refl 890
law 944
subst 941 890 934 943 945
refl 935
law 947
subst 939 934 890 946 948
+ 931 1
+ 782 856
= 950 951
* 198 120
+ 953 5
+ 954 1
+ 953 8
= 955 956
all 957
spec 23 57 175
spec 958 58 959
spec 952 17 960
subst 933 935 891 949 961
= 928 426
refl 926
law 964
subst 963 56 59 175 965
subst 929 930 891 962 966
mulS 17 8
law 968
subst 925 926 891 967 969
= 920 797
addS 5 1
law 972
refl 889
law 974
subst 971 888 9 973 975
subst 921 922 891 970 976
intro 977
gen 978
mp 894 918 979
gen 980
gen 981
mp 63 887 982
intro 983
* 97 5
= 748 985
imp 53 986
all 987
= 754 36
ind 53
= 761 1
* 0 5
= 1 992
spec 37 1 175
refl 36
law 995
subst 993 36 0 994 996
subst 991 0 36 997 766
mp 989 990 998
= 799 1
= 795 1
+ 52 5
* 6 17
= 1 1003
spec 50 1 175
spec 49 5 1005
refl 985
law 1007
subst 1004 985 1002 1006 1008
= 795 631
refl 793
law 1011
subst 1010 47 52 175 1012
subst 1001 1002 985 1009 1013
subst 1000 793 985 1014 802
intro 1015
gen 1016
mp 988 999 1017
gen 1018
mp 55 984 1019
intro 1020
* 6 97
+ 748 97
= 1022 1023
imp 49 1024
all 1025
+ 754 0
= 179 1027
ind 49
= 183 1
+ 761 0
= 1 1031
add0 754
law 1033
refl 1027
law 1035
subst 1032 1027 754 1034 1036
subst 760 754 1027 1037 769
subst 1030 0 1027 1038 187
mp 1028 1029 1039
* 86 6
= 1041 1
* 86 5
+ 1043 86
= 1044 1
+ 48 6
+ 57 5
+ 1047 86
= 1048 1
+ 48 5
s 1050
+ 1047 17
s 1052
= 1053 1
+ 793 1
s 1055
+ 795 5
s 1057
= 1058 1
+ 793 97
+ 795 6
+ 1 6
= 1061 1062
refl 1060
law 1064
subst 1063 793 748 805 1065
= 1 1061
addS 793 1
law 1068
subst 1067 1060 1056 1069 1065
subst 1059 1060 1023 1066 1070
= 1053 97
+ 1047 1
+ 810 5
= 1073 1074
+ 782 5
+ 1076 1
+ 938 5
= 1077 1078
all 1079
spec 29 47 175
spec 1080 1 1081
spec 1075 5 1082
refl 1051
law 1084
subst 1072 1050 1055 1083 1085
subst 1054 1056 1023 1071 1086
addS 48 5
law 1088
subst 1049 1051 1023 1087 1089
+ 1 86
= 1044 1091
subst 1092 46 48 175 343
subst 1045 1046 1023 1090 1093
mulS 6 1
law 1095
subst 1042 341 1023 1094 1096
intro 1097
gen 1098
mp 1026 1040 1099
gen 1100
mp 51 1021 1101
intro 1102
* 39 97
= 1104 97
imp 44 1105
all 1106
* 39 0
= 1108 0
ind 44
mul0 39
law 1111
mp 1109 1110 1112
* 39 6
= 1114 1
+ 43 39
* 39 5
+ 1117 39
= 1118 1
+ 43 0
s 1120
+ 1117 0
s 1122
= 1123 1
s 43
s 1117
= 1126 97
refl 1125
law 1128
subst 1127 43 1 175 1129
= 1123 97
add0 43
law 1132
refl 1121
law 1134
subst 1131 1120 43 1133 1135
subst 1124 1125 97 1130 1136
addS 43 0
law 1138
subst 1119 1121 97 1137 1139
mulS 39 1
law 1141
subst 1115 1116 97 1140 1142
intro 1143
gen 1144
mp 1107 1113 1145
mp 45 1103 1146
intro 1147
* 5 39
= 1149 1
+ 754 1
+ 761 5
= 1152 1
= 1152 13
refl 1151
law 1155
subst 1154 754 0 766 1156
subst 1153 2 1 741 1157
mulS 1 0
law 1159
subst 1150 1151 1 1158 1160
gen 1161
mp 42 1148 1162
intro 1163
* 0 97
= 1165 0
imp 37 1166
all 1167
* 0 0
= 1169 0
ind 37
mul0 0
law 1172
mp 1170 1171 1173
* 0 6
= 1175 1
+ 36 0
+ 992 0
= 1178 1
add0 36
law 1180
subst 1179 36 0 175 1181
mulS 0 1
law 1183
subst 1176 1177 0 1182 1184
intro 1185
gen 1186
mp 1168 1174 1187
mp 38 1164 1188
intro 1189
+ 120 18
= 1191 1
+ 841 5
= 1193 1
+ 5 17
+ 1195 1
+ 17 120
+ 1197 1
+ 17 436
= 1198 1199
+ 410 1
+ 120 8
= 1201 1202
all 1203
spec 23 5 175
spec 1204 17 1205
spec 1200 1 1206
= 1193 13
spec 652 5 653
refl 19
law 1210
subst 1208 18 1195 1209 1211
subst 1194 1196 31 1207 1212
= 1 1193
+ 841 1
+ 120 25
= 1215 1216
+ 438 1
+ 198 8
= 1218 1219
all 1220
spec 23 17 175
spec 1221 5 1222
spec 1217 1 1223
subst 1214 19 20 1224 1211
subst 1192 19 31 1213 1225
gen 1226
gen 1227
gen 1228
mp 35 1190 1229
intro 1230
+ 17 13
+ 410 17
= 1 1233
spec 1221 1 1222
spec 1203 5 1235
refl 26
law 1237
subst 1234 26 1232 1236 1238
= 1191 436
= 25 631
spec 15 5 175
spec 1241 1 1242
refl 20
law 1244
subst 1240 8 13 1243 1245
subst 1192 1232 26 1239 1246
subst 1194 20 26 1247 1224
gen 1248
gen 1249
gen 1250
mp 30 1231 1251
intro 1252
+ 18 97
+ 17 888
= 1254 1255
imp 21 1256
all 1257
+ 8 0
+ 5 468
= 1259 1260
ind 21
+ 18 0
= 1263 1
= 18 25
= 1 470
refl 468
law 1267
subst 1266 468 1 474 1268
refl 8
law 1270
subst 1265 1 468 1269 1271
add0 8
law 1273
subst 1264 8 1260 1272 1274
mp 1261 1262 1275
+ 841 6
= 1277 1
s 19
s 1193
= 1280 1
s 20
s 1191
= 1283 1
+ 17 9
+ 120 923
= 1286 436
= 1 919
refl 888
law 1289
subst 1288 888 9 973 1290
refl 1285
law 1292
subst 1287 9 888 1291 1293
= 1 1286
addS 17 8
law 1296
subst 1295 1285 1282 1297 1293
subst 1284 1285 1255 1294 1298
= 1280 97
refl 1279
law 1301
subst 1300 19 20 175 1302
subst 1281 1282 1255 1299 1303
addS 18 1
law 1305
subst 1278 1279 1255 1304 1306
intro 1307
gen 1308
mp 1258 1276 1309
gen 1310
gen 1311
mp 24 1253 1312
intro 1313
+ 97 5
= 888 1315
imp 14 1316
all 1317
= 468 2
ind 14
= 470 1
+ 0 5
= 1 1322
refl 2
law 1324
subst 1323 2 1 741 1325
subst 1321 1 2 1326 474
mp 1319 1320 1327
= 919 1
= 923 1
s 13
+ 6 17
= 1 1332
spec 11 1 175
spec 10 5 1334
refl 1315
law 1336
subst 1333 1315 1331 1335 1337
= 923 97
refl 9
law 1340
subst 1339 8 13 175 1341
subst 1330 1331 1315 1338 1342
subst 1329 9 1315 1343 973
intro 1344
gen 1345
mp 1318 1328 1346
gen 1347
mp 16 1314 1348
intro 1349
+ 6 97
s 888
= 1351 1352
imp 10 1353
all 1354
+ 97 0
= 1356 469
ind 10
+ 6 0
= 1359 1
subst 584 1 468 1269 609
add0 97
law 1362
subst 1360 97 469 1361 1363
mp 1357 1358 1364
+ 86 6
= 1366 1
s 7
+ 86 5
s 1369
= 1370 1
s 9
s 923
= 1373 97
refl 1372
law 1375
subst 1374 9 888 1291 1376
= 1370 97
refl 1368
law 1379
subst 1378 7 9 175 1380
subst 1371 1372 1352 1377 1381
addS 6 1
law 1383
subst 1367 1368 1352 1382 1384
intro 1385
gen 1386
mp 1355 1365 1387
gen 1388
mp 12 1350 1389
intro 1390
+ 0 97
= 1392 97
imp 3 1393
all 1394
+ 0 0
= 1396 0
ind 3
add0 0
law 1399
mp 1397 1398 1400
+ 0 6
= 1402 1
s 2
s 1322
= 1405 97
refl 1404
law 1407
subst 1406 2 1 175 1408
addS 0 1
law 1410
subst 1403 1404 97 1409 1411
intro 1412
gen 1413
mp 1395 1401 1414
mp 4 1391 1415"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = n1) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = n1)))))) :=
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
