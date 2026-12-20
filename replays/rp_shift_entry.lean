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
s 0
v n0
+ 1 2
v n3
s 4
v n4
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n5
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
* 8 2
v n1
= 24 25
imp 26 10
all 27
imp 28 10
+ 14 25
= 30 16
imp 31 10
all 32
imp 33 10
imp 34 10
imp 13 35
imp 36 10
imp 29 37
imp 23 38
all 39
all 40
all 41
all 42
all 43"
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
v n5
+ 76 5
v n3
s 78
v n4
* 79 80
s 81
* 1 82
+ 83 17
= 77 84
bot
imp 85 86
all 87
imp 88 86
s 17
+ 90 1
= 91 82
imp 92 86
all 93
imp 94 86
hyp
= 76 84
imp 97 86
all 98
imp 99 86
imp 100 86
imp 95 101
mp 95 96 96
intro 103
intro 104
mp 102 96 105
intro 106
dne 107
mp 95 96 108
mp 100 96 96
intro 110
intro 111
mp 102 96 112
intro 113
dne 114
v n6
+ 116 17
s 80
* 118 76
s 119
* 1 120
+ 121 78
= 117 122
imp 123 86
all 124
imp 125 86
* 120 1
= 127 17
imp 128 86
all 129
v n7
+ 131 78
s 76
* 133 116
s 134
* 1 135
+ 136 80
= 132 137
imp 138 86
all 139
imp 140 86
* 8 120
+ 142 78
= 117 143
spec 139 8 96
+ 1 78
* 18 135
+ 147 80
= 146 148
* 5 120
+ 150 78
= 1 131
refl 116
law 153
subst 152 116 151 96 154
* 17 135
+ 156 80
+ 157 1
= 158 148
= 1 78
* 135 5
= 1 161
refl 127
law 163
subst 162 127 17 96 164
refl 17
law 166
subst 160 17 127 165 167
+ 157 161
= 169 1
* 80 76
* 1 171
* 1 76
* 5 171
* 5 76
+ 175 78
+ 174 176
+ 5 177
+ 173 178
+ 172 179
+ 1 180
= 1 148
= 148 1
+ 174 175
+ 5 184
+ 173 185
+ 172 186
+ 1 187
+ 188 78
* 76 116
* 5 190
* 5 116
* 17 190
* 17 116
+ 193 194
+ 17 195
+ 192 196
+ 191 197
+ 5 198
+ 199 80
= 200 1
+ 187 78
+ 1 202
+ 198 80
+ 5 204
= 205 8
= 204 1
+ 186 78
+ 172 208
+ 197 80
+ 191 210
+ 191 1
= 211 212
= 210 1
+ 185 78
+ 173 215
+ 196 80
+ 192 217
+ 192 1
= 218 219
= 217 1
+ 184 78
+ 5 222
+ 195 80
+ 17 224
= 225 25
+ 195 1
+ 194 1
+ 193 228
= 227 229
* 116 131
* 78 231
+ 232 5
+ 233 1
+ 232 8
= 234 235
all 236
spec 23 174 96
spec 237 175 238
spec 230 78 239
refl 223
law 241
subst 226 222 177 240 242
+ 196 1
+ 17 227
= 244 245
+ 78 5
+ 247 1
+ 78 8
= 248 249
all 250
spec 23 5 96
spec 251 184 252
spec 246 78 253
subst 221 223 178 243 254
refl 216
law 256
subst 220 215 178 255 257
+ 197 1
+ 192 244
= 259 260
* 17 131
+ 262 5
+ 263 1
+ 262 8
= 264 265
all 266
spec 23 173 96
spec 267 185 268
spec 261 78 269
subst 214 216 179 258 270
refl 209
law 272
subst 213 208 179 271 273
+ 198 1
+ 191 259
= 275 276
* 17 231
+ 278 5
+ 279 1
+ 278 8
= 280 281
all 282
spec 23 172 96
spec 283 186 284
spec 277 78 285
subst 207 209 180 274 286
refl 203
law 288
subst 206 202 180 287 289
+ 199 1
+ 5 275
= 291 292
spec 23 1 96
spec 22 187 294
spec 293 78 295
subst 201 203 181 290 296
+ 1 80
= 148 298
= 147 1
+ 171 76
+ 39 301
* 13 302
+ 5 17
+ 190 116
+ 39 305
* 304 306
= 307 1
+ 172 173
+ 1 309
+ 310 185
+ 191 192
+ 5 312
+ 313 196
= 314 1
+ 309 185
+ 1 316
+ 312 196
+ 5 318
= 319 8
+ 312 1
+ 191 219
= 321 322
spec 283 173 284
spec 323 185 324
refl 317
law 326
subst 320 316 187 325 327
+ 313 1
+ 5 321
= 329 330
spec 22 309 294
spec 331 185 332
subst 315 317 188 328 333
* 1 302
* 5 302
+ 335 336
* 5 306
* 17 306
+ 338 339
= 340 1
+ 310 336
+ 313 339
= 343 329
= 339 1
* 5 39
* 5 301
+ 346 347
* 17 39
* 17 305
+ 349 350
= 351 1
+ 5 347
+ 17 350
= 354 25
+ 190 1
* 17 356
+ 193 58
= 357 358
* 78 8
* 78 5
* 78 1
+ 361 362
= 360 363
all 364
spec 62 5 96
spec 365 171 366
spec 359 76 367
refl 353
law 369
subst 355 347 184 368 370
+ 1 350
= 351 372
spec 41 5 96
refl 348
law 375
subst 373 346 5 374 376
subst 352 353 185 371 377
+ 39 1
* 17 379
+ 349 58
= 380 381
spec 365 39 366
spec 382 301 383
subst 345 348 185 378 384
refl 342
law 386
subst 344 336 185 385 387
+ 1 339
= 340 389
= 338 1
* 1 301
+ 40 392
* 5 305
+ 346 394
= 395 1
+ 1 392
+ 5 394
= 398 8
* 5 356
+ 191 47
= 400 401
spec 62 1 96
spec 61 171 403
spec 402 76 404
refl 397
law 406
subst 399 392 309 405 407
+ 1 394
= 395 409
spec 41 1 96
refl 393
law 412
subst 410 40 1 411 413
subst 396 397 310 408 414
* 5 379
+ 346 47
= 416 417
spec 61 39 403
spec 418 301 419
subst 391 393 310 415 420
refl 337
law 422
subst 390 335 310 421 423
subst 341 342 311 388 424
* 304 1
+ 47 58
= 426 427
spec 68 1 96
spec 67 5 429
spec 428 302 430
subst 308 337 311 425 431
subst 308 311 188 334 432
* 13 120
* 304 135
= 435 426
= 135 1
+ 301 39
+ 305 39
= 439 1
+ 39 76
+ 171 441
+ 190 379
+ 39 356
= 443 444
+ 231 8
+ 231 1
+ 5 447
= 446 448
all 449
spec 34 171 96
spec 450 39 451
spec 445 76 452
+ 76 39
+ 171 454
+ 116 39
+ 190 456
= 457 356
+ 116 1
+ 1 116
= 459 460
spec 15 76 96
spec 461 39 462
refl 455
law 464
subst 458 454 441 463 465
+ 305 1
+ 190 459
= 467 468
+ 231 5
+ 470 1
= 471 446
all 472
spec 23 171 96
spec 473 76 474
spec 469 39 475
subst 440 455 442 466 476
subst 440 442 302 453 477
s 301
= 1 439
+ 301 0
s 481
+ 305 0
s 483
s 1
= 484 485
add0 301
law 487
refl 482
law 489
subst 486 481 301 488 490
addS 301 0
law 492
subst 440 482 479 491 493
refl 438
law 495
subst 480 438 479 494 496
= 135 485
= 134 1
+ 39 80
* 500 76
* 441 116
= 502 1
+ 76 171
spec 461 171 462
* 39 76
+ 506 171
* 39 116
+ 508 190
+ 1 190
= 509 510
spec 44 76 96
refl 507
law 513
subst 511 506 76 512 514
* 441 1
* 76 1
+ 43 517
= 516 518
+ 39 5
* 520 1
+ 43 47
= 521 522
all 523
spec 68 39 96
spec 524 80 525
spec 519 76 526
subst 503 507 504 515 527
subst 503 504 301 505 528
* 1 116
= 134 530
= 133 1
+ 80 39
+ 76 1
+ 1 76
= 534 535
spec 15 80 96
spec 536 39 537
= 1 454
= 454 1
+ 80 0
s 541
+ 76 0
s 543
= 544 485
add0 80
law 546
refl 542
law 548
subst 545 541 80 547 549
addS 80 0
law 551
subst 540 542 118 550 552
refl 533
law 554
subst 539 533 118 553 555
subst 532 533 500 538 556
refl 119
law 558
subst 531 118 500 557 559
subst 499 501 301 529 560
refl 120
law 562
subst 498 119 301 561 563
subst 437 479 438 497 564
subst 437 438 302 478 565
refl 434
law 567
subst 436 120 302 566 568
= 147 136
+ 1 17
= 25 571
spec 15 5 96
spec 572 1 573
refl 142
law 575
subst 570 8 13 574 576
subst 300 434 303 569 577
subst 300 303 188 433 578
refl 143
law 580
subst 299 142 188 579 581
subst 183 189 181 297 582
subst 182 143 181 583 581
+ 178 310
+ 194 80
+ 193 586
+ 17 587
+ 588 313
= 589 1
+ 173 177
+ 172 591
+ 1 592
+ 5 593
+ 192 587
+ 191 595
+ 5 596
+ 17 597
= 598 1
+ 5 592
+ 1 600
+ 17 596
+ 5 602
= 603 8
= 602 1
+ 5 591
+ 172 606
+ 17 595
+ 191 608
= 609 212
+ 17 219
+ 192 25
= 611 612
+ 78 1
+ 5 614
= 249 615
all 616
spec 34 5 96
spec 617 173 618
spec 613 177 619
refl 607
law 621
subst 610 606 179 620 622
+ 17 212
+ 191 25
= 624 625
spec 617 172 618
spec 626 591 627
subst 605 607 180 623 628
refl 601
law 630
subst 604 600 180 629 631
spec 617 1 618
spec 32 592 633
subst 599 601 181 632 634
+ 177 310
+ 5 636
+ 587 313
+ 17 638
= 639 25
= 638 1
+ 173 176
+ 172 642
+ 1 643
+ 174 644
+ 192 586
+ 191 646
+ 5 647
+ 193 648
= 649 1
+ 174 643
+ 1 651
+ 193 647
+ 5 653
= 654 8
= 653 1
+ 174 642
+ 172 657
+ 193 646
+ 191 659
= 660 212
+ 193 219
+ 193 1
+ 192 663
= 662 664
+ 232 1
+ 5 666
= 235 667
all 668
spec 34 174 96
spec 669 173 670
spec 665 176 671
refl 658
law 673
subst 661 657 591 672 674
+ 193 212
+ 191 663
= 676 677
spec 669 172 670
spec 678 642 679
subst 656 658 592 675 680
refl 652
law 682
subst 655 651 592 681 683
+ 193 8
+ 5 663
= 685 686
spec 669 1 670
spec 687 643 688
subst 650 652 593 684 689
+ 176 310
+ 174 691
+ 586 313
+ 193 693
= 694 663
= 693 1
+ 173 78
+ 172 697
+ 1 698
+ 175 699
+ 192 80
+ 191 701
+ 5 702
+ 194 703
= 704 1
+ 175 698
+ 1 706
+ 194 702
+ 5 708
= 709 8
= 708 1
+ 175 697
+ 172 712
+ 194 701
+ 191 714
= 715 212
+ 194 219
+ 192 228
= 717 718
* 78 131
+ 720 8
+ 720 1
+ 5 722
= 721 723
all 724
spec 34 175 96
spec 725 173 726
spec 719 78 727
refl 713
law 729
subst 716 712 642 728 730
+ 194 212
+ 191 228
= 732 733
spec 725 172 726
spec 734 697 735
subst 711 713 643 731 736
refl 707
law 738
subst 710 706 643 737 739
+ 194 8
+ 5 228
= 741 742
spec 725 1 726
spec 743 698 744
subst 705 707 644 740 745
+ 78 310
+ 175 747
+ 80 313
+ 194 749
= 750 228
= 749 1
+ 78 309
+ 1 753
+ 80 312
+ 5 755
= 756 8
= 755 1
+ 78 173
+ 172 759
+ 80 192
+ 191 761
= 762 212
+ 80 1
= 764 298
spec 15 78 96
spec 765 173 766
refl 760
law 768
subst 763 759 697 767 769
+ 80 212
+ 191 764
= 771 772
+ 76 8
+ 5 534
= 774 775
all 776
spec 34 78 96
spec 777 172 778
spec 773 173 779
subst 758 760 698 770 780
refl 754
law 782
subst 757 753 698 781 783
+ 80 8
+ 5 764
= 785 786
spec 777 1 778
spec 787 309 788
subst 752 754 699 784 789
refl 748
law 791
subst 751 747 699 790 792
+ 586 1
+ 194 764
= 794 795
+ 720 5
+ 797 1
= 798 721
all 799
spec 23 175 96
spec 800 78 801
spec 796 310 802
subst 696 748 700 793 803
subst 696 700 644 746 804
refl 692
law 806
subst 695 691 644 805 807
+ 587 1
+ 193 794
= 809 810
spec 237 176 238
spec 811 310 812
subst 641 692 645 808 813
subst 641 645 593 690 814
refl 637
law 816
subst 640 636 593 815 817
+ 588 1
+ 17 809
= 819 820
spec 251 177 252
spec 821 310 822
subst 590 637 594 818 823
subst 590 594 181 635 824
+ 178 127
+ 588 161
= 827 819
= 161 1
* 302 1
* 306 5
= 831 1
* 301 1
+ 43 833
* 39 5
* 305 5
+ 835 836
= 837 1
+ 1 833
+ 5 836
= 840 8
= 836 1
* 171 1
+ 843 517
* 190 5
* 116 5
+ 845 846
= 847 1
+ 172 517
+ 191 846
= 850 212
* 116 1
= 852 530
spec 54 76 96
spec 853 1 854
refl 849
law 856
subst 851 517 173 855 857
+ 1 846
= 847 859
= 845 1
* 80 173
* 76 192
= 863 1
* 1 80
* 865 76
* 175 1
* 5 517
= 867 868
spec 74 1 96
spec 73 80 870
spec 869 76 871
* 80 1
* 873 76
* 76 5
* 875 116
= 876 530
= 517 173
spec 54 80 96
spec 878 1 879
refl 874
law 881
subst 877 873 865 880 882
= 1 876
* 875 1
* 76 47
= 885 886
* 846 1
* 116 47
= 888 889
all 890
spec 74 80 96
spec 891 1 892
spec 887 76 893
subst 884 874 862 894 882
subst 864 874 866 883 895
subst 864 866 172 872 896
* 80 517
* 76 846
= 899 517
refl 898
law 901
subst 900 517 173 855 902
* 190 1
* 76 852
= 904 905
spec 891 76 892
spec 906 1 907
subst 861 898 862 903 908
subst 861 862 172 897 909
refl 844
law 911
subst 860 843 172 910 912
subst 848 849 309 858 913
* 305 1
+ 904 852
= 915 916
* 470 1
* 231 1
+ 919 47
= 918 920
all 921
spec 68 171 96
spec 922 76 923
spec 917 1 924
subst 842 844 309 914 925
refl 839
law 927
subst 841 833 309 926 928
+ 1 836
= 837 930
spec 44 1 96
refl 834
law 933
subst 931 43 1 932 934
subst 838 839 310 929 935
* 306 1
+ 43 915
= 937 938
spec 524 301 525
spec 939 1 940
subst 832 834 310 936 941
= 161 52
subst 943 120 302 566 164
subst 829 830 310 942 944
refl 826
law 946
subst 828 127 310 945 947
+ 1 161
= 169 949
= 157 1
= 157 298
= 156 1
= 156 58
refl 150
law 955
subst 954 120 302 566 956
subst 953 336 185 385 957
refl 151
law 959
subst 952 150 185 958 960
subst 951 215 178 255 961
+ 151 127
refl 963
law 964
subst 950 151 178 962 965
subst 170 826 585 948 966
subst 170 585 181 825 967
subst 170 181 143 584 968
subst 159 127 17 168 969
subst 149 151 116 155 970
mp 144 145 971
intro 972
mp 141 96 973
intro 974
gen 975
mp 130 96 976
intro 977
dne 978
mp 126 96 979
intro 980
gen 981
mp 99 115 982
intro 983
dne 984
mp 89 109 985
intro 986
intro 987
intro 988
gen 989
gen 990
gen 991
gen 992
gen 993
intro 994
* 57 485
* 5 485
* 17 997
= 996 998
imp 72 999
all 1000
* 47 0
* 1 0
* 5 1003
= 1002 1004
ind 72
* 57 0
= 1007 1
= 0 1
* 5 0
* 17 0
= 1011 58
= 1 1010
mul0 1
law 1014
refl 1003
law 1016
subst 1013 1003 0 1015 1017
refl 1010
law 1019
subst 1012 0 1003 1018 1020
= 1 1011
mul0 5
law 1023
subst 1022 1010 0 1024 1020
subst 1009 1010 1004 1021 1025
mul0 47
law 1027
subst 1008 0 1004 1026 1028
mp 1005 1006 1029
* 78 17
* 1031 6
= 1032 1
+ 70 57
* 1031 5
+ 1035 1031
= 1036 1
+ 71 57
* 78 57
+ 1039 1031
= 1040 1
+ 47 5
* 17 1042
+ 57 17
* 78 1044
= 1045 362
* 17 6
= 1 1047
mulS 5 1
law 1049
refl 997
law 1051
subst 1048 997 1042 1050 1052
refl 1043
law 1054
subst 1046 1042 997 1053 1055
= 1 1045
+ 57 1
* 78 1058
+ 1039 362
= 1059 1060
* 80 8
* 80 5
+ 1063 873
= 1062 1064
all 1065
spec 62 17 96
spec 1066 47 1067
spec 1061 5 1068
subst 1057 1043 1038 1069 1055
subst 1041 1043 998 1056 1070
+ 1 1031
= 1036 1072
refl 1034
law 1074
subst 1073 70 71 96 1075
subst 1037 1038 998 1071 1076
mulS 57 1
law 1078
subst 1033 1034 998 1077 1079
intro 1080
gen 1081
mp 1001 1030 1082
gen 1083
gen 1084
mp 75 995 1085
intro 1086
+ 78 17
* 1088 5
= 1089 1
* 1 18
* 5 1088
= 1092 1
* 1 17
+ 1094 52
* 5 78
* 5 17
+ 1096 1097
= 1098 1
+ 58 52
+ 361 1097
+ 361 1
= 1101 1102
spec 54 1 96
spec 53 5 1104
refl 1100
law 1106
subst 1103 52 47 1105 1107
+ 1 1097
= 1098 1109
spec 53 17 1104
refl 1095
law 1112
subst 1110 1094 58 1111 1113
subst 1099 1100 65 1108 1114
* 5 614
+ 1096 47
= 1116 1117
spec 61 17 403
spec 1118 5 1119
subst 1093 1095 65 1115 1120
* 1088 1
* 1 1088
= 1122 1123
spec 54 18 96
spec 1124 1 1125
subst 1090 1091 65 1121 1126
gen 1127
gen 1128
gen 1129
mp 69 1087 1130
intro 1131
+ 5 485
* 17 1133
* 17 485
+ 57 1135
= 1134 1136
imp 60 1137
all 1138
+ 1 0
* 5 1140
+ 47 1010
= 1141 1142
ind 60
+ 5 0
* 17 1145
= 1146 1
= 57 1
+ 47 0
+ 57 0
= 1150 1058
refl 1149
law 1152
subst 1151 0 1010 1025 1153
= 1 1150
add0 47
law 1156
subst 1155 1149 47 1157 1153
subst 1148 1149 1142 1154 1158
= 1146 58
add0 1
law 1161
refl 1141
law 1163
subst 1160 1140 1 1162 1164
subst 1147 47 1142 1159 1165
mp 1143 1144 1166
+ 17 6
* 78 1168
= 1169 1
* 17 9
s 18
* 78 1172
= 1173 1
+ 56 17
* 78 18
+ 1176 78
= 1177 1
+ 59 17
+ 1031 361
+ 1180 78
= 1181 1
+ 58 17
+ 57 1183
+ 361 78
+ 1031 1185
+ 1031 1
= 1186 1187
* 78 6
= 1 1189
mulS 17 1
law 1191
refl 1135
law 1193
subst 1190 1135 1183 1192 1194
refl 1184
law 1196
subst 1188 1183 1135 1195 1197
+ 1180 1
+ 1031 1102
= 1199 1200
* 80 78
+ 1202 5
+ 1203 1
+ 1202 8
= 1204 1205
all 1206
spec 23 57 96
spec 1207 58 1208
spec 1201 17 1209
subst 1182 1184 1136 1198 1210
= 1177 146
refl 1175
law 1213
subst 1212 56 59 96 1214
subst 1178 1179 1136 1211 1215
mulS 17 8
law 1217
subst 1174 1175 1136 1216 1218
= 1169 362
addS 5 1
law 1221
refl 1134
law 1223
subst 1220 1133 9 1222 1224
subst 1170 1171 1136 1219 1225
intro 1226
gen 1227
mp 1139 1167 1228
gen 1229
gen 1230
mp 63 1132 1231
intro 1232
* 485 5
= 997 1234
imp 53 1235
all 1236
= 1003 36
ind 53
= 1010 1
* 0 5
= 1 1241
spec 37 1 96
refl 36
law 1244
subst 1242 36 0 1243 1245
subst 1240 0 36 1246 1015
mp 1238 1239 1247
= 1047 1
= 1044 1
+ 52 5
* 6 17
= 1 1252
spec 50 1 96
spec 49 5 1254
refl 1234
law 1256
subst 1253 1234 1251 1255 1257
= 1044 571
refl 1042
law 1260
subst 1259 47 52 96 1261
subst 1250 1251 1234 1258 1262
subst 1249 1042 1234 1263 1050
intro 1264
gen 1265
mp 1237 1248 1266
gen 1267
mp 55 1233 1268
intro 1269
* 6 485
+ 997 485
= 1271 1272
imp 49 1273
all 1274
* 485 0
+ 1003 0
= 1276 1277
ind 49
* 6 0
= 1280 1
+ 1010 0
= 1 1282
add0 1003
law 1284
refl 1277
law 1286
subst 1283 1277 1003 1285 1287
subst 1009 1003 1277 1288 1018
mul0 485
law 1290
subst 1281 0 1277 1289 1291
mp 1278 1279 1292
* 90 6
= 1294 1
+ 46 6
* 90 5
+ 1297 90
= 1298 1
+ 48 6
+ 57 5
+ 1301 90
= 1302 1
+ 48 5
s 1304
+ 1301 17
s 1306
= 1307 1
+ 1042 1
s 1309
+ 1044 5
s 1311
= 1312 1
+ 1042 485
+ 1044 6
+ 1 6
= 1315 1316
refl 1314
law 1318
subst 1317 1042 997 1053 1319
= 1 1315
addS 1042 1
law 1322
subst 1321 1314 1310 1323 1319
subst 1313 1314 1272 1320 1324
= 1307 485
+ 1301 1
+ 1058 5
= 1327 1328
+ 1031 5
+ 1330 1
+ 1187 5
= 1331 1332
all 1333
spec 29 47 96
spec 1334 1 1335
spec 1329 5 1336
refl 1305
law 1338
subst 1326 1304 1309 1337 1339
subst 1308 1310 1272 1325 1340
addS 48 5
law 1342
subst 1303 1305 1272 1341 1343
+ 1 90
= 1298 1345
refl 1296
law 1347
subst 1346 46 48 96 1348
subst 1299 1300 1272 1344 1349
mulS 6 1
law 1351
subst 1295 1296 1272 1350 1352
intro 1353
gen 1354
mp 1275 1293 1355
gen 1356
mp 51 1270 1357
intro 1358
* 39 485
= 1360 485
imp 44 1361
all 1362
* 39 0
= 1364 0
ind 44
mul0 39
law 1367
mp 1365 1366 1368
* 39 6
= 1370 1
+ 43 39
+ 835 39
= 1373 1
+ 43 0
s 1375
+ 835 0
s 1377
= 1378 1
s 43
s 835
= 1381 485
refl 1380
law 1383
subst 1382 43 1 96 1384
= 1378 485
add0 43
law 1387
refl 1376
law 1389
subst 1386 1375 43 1388 1390
subst 1379 1380 485 1385 1391
addS 43 0
law 1393
subst 1374 1376 485 1392 1394
mulS 39 1
law 1396
subst 1371 1372 485 1395 1397
intro 1398
gen 1399
mp 1363 1369 1400
mp 45 1359 1401
intro 1402
= 346 1
+ 1003 1
+ 1010 5
= 1406 1
spec 3 1 96
= 1406 13
refl 1405
law 1410
subst 1409 1003 0 1015 1411
subst 1407 2 1 1408 1412
mulS 1 0
law 1414
subst 1404 1405 1 1413 1415
gen 1416
mp 42 1403 1417
intro 1418
* 0 485
= 1420 0
imp 37 1421
all 1422
* 0 0
= 1424 0
ind 37
mul0 0
law 1427
mp 1425 1426 1428
* 0 6
= 1430 1
+ 36 0
+ 1241 0
= 1433 1
add0 36
law 1435
subst 1434 36 0 96 1436
mulS 0 1
law 1438
subst 1431 1432 0 1437 1439
intro 1440
gen 1441
mp 1423 1429 1442
mp 38 1419 1443
intro 1444
+ 78 18
= 1446 1
+ 1088 5
= 1448 1
+ 304 1
+ 17 78
+ 1451 1
+ 17 614
= 1452 1453
spec 251 17 252
spec 1454 1 1455
= 1448 13
= 614 146
spec 15 17 96
spec 1458 5 1459
refl 19
law 1461
subst 1457 18 304 1460 1462
subst 1449 1450 31 1456 1463
= 1 1448
+ 1088 1
+ 78 25
= 1466 1467
+ 80 5
+ 1469 1
= 1470 785
all 1471
spec 23 17 96
spec 1472 5 1473
spec 1468 1 1474
subst 1465 19 20 1475 1462
subst 1447 19 31 1464 1476
gen 1477
gen 1478
gen 1479
mp 35 1445 1480
intro 1481
+ 17 13
+ 247 17
= 1 1484
spec 1472 1 1473
spec 250 5 1486
refl 26
law 1488
subst 1485 26 1483 1487 1489
= 1446 614
refl 20
law 1492
subst 1491 8 13 574 1493
subst 1447 1483 26 1490 1494
subst 1449 20 26 1495 1475
gen 1496
gen 1497
gen 1498
mp 30 1482 1499
intro 1500
+ 18 485
+ 17 1133
= 1502 1503
imp 21 1504
all 1505
+ 8 0
+ 5 1140
= 1507 1508
ind 21
+ 18 0
= 1511 1
= 18 25
= 1 1145
refl 1140
law 1515
subst 1514 1140 1 1162 1516
refl 8
law 1518
subst 1513 1 1140 1517 1519
add0 8
law 1521
subst 1512 8 1508 1520 1522
mp 1509 1510 1523
+ 1088 6
= 1525 1
s 19
s 1448
= 1528 1
s 20
s 1446
= 1531 1
+ 17 9
+ 78 1172
= 1534 614
= 1 1168
refl 1133
law 1537
subst 1536 1133 9 1222 1538
refl 1533
law 1540
subst 1535 9 1133 1539 1541
= 1 1534
addS 17 8
law 1544
subst 1543 1533 1530 1545 1541
subst 1532 1533 1503 1542 1546
= 1528 485
refl 1527
law 1549
subst 1548 19 20 96 1550
subst 1529 1530 1503 1547 1551
addS 18 1
law 1553
subst 1526 1527 1503 1552 1554
intro 1555
gen 1556
mp 1506 1524 1557
gen 1558
gen 1559
mp 24 1501 1560
intro 1561
+ 485 5
= 1133 1563
imp 14 1564
all 1565
= 1140 2
ind 14
= 1145 1
+ 0 5
= 1 1570
refl 2
law 1572
subst 1571 2 1 1408 1573
subst 1569 1 2 1574 1162
mp 1567 1568 1575
= 1168 1
= 1172 1
s 13
+ 6 17
= 1 1580
spec 11 1 96
spec 10 5 1582
refl 1563
law 1584
subst 1581 1563 1579 1583 1585
= 1172 485
refl 9
law 1588
subst 1587 8 13 96 1589
subst 1578 1579 1563 1586 1590
subst 1577 9 1563 1591 1222
intro 1592
gen 1593
mp 1566 1576 1594
gen 1595
mp 16 1562 1596
intro 1597
+ 6 485
s 1133
= 1599 1600
imp 10 1601
all 1602
+ 485 0
s 1140
= 1604 1605
ind 10
+ 6 0
= 1608 1
= 6 485
refl 485
law 1611
subst 1610 1 1140 1517 1612
add0 485
law 1614
subst 1609 485 1605 1613 1615
mp 1606 1607 1616
+ 90 6
= 1618 1
s 7
+ 90 5
s 1621
= 1622 1
s 9
s 1172
= 1625 485
refl 1624
law 1627
subst 1626 9 1133 1539 1628
= 1622 485
refl 1620
law 1631
subst 1630 7 9 96 1632
subst 1623 1624 1600 1629 1633
addS 6 1
law 1635
subst 1619 1620 1600 1634 1636
intro 1637
gen 1638
mp 1603 1617 1639
gen 1640
mp 12 1598 1641
intro 1642
+ 0 485
= 1644 485
imp 3 1645
all 1646
+ 0 0
= 1648 0
ind 3
add0 0
law 1651
mp 1649 1650 1652
+ 0 6
= 1654 1
s 2
s 1570
= 1657 485
refl 1656
law 1659
subst 1658 2 1 96 1660
addS 0 1
law 1662
subst 1655 1656 485 1661 1663
intro 1664
gen 1665
mp 1647 1653 1666
mp 4 1643 1667"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ ((Nat.succ n2) * n1)) * n5) = n4) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, (((n0 + n4) = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∃ n5 : Nat, (((Nat.succ ((Nat.succ n2) * n1)) * n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, ((n0 + n4) = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3))))))))))) :=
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
