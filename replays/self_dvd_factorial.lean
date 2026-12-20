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
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
* 2 14
+ 19 1
= 4 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 18 25
imp 26 6
s 4
+ 28 2
v n6
= 29 30
imp 31 6
all 32
imp 33 6
s 12
+ 35 2
v n3
* 28 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 12
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
* 28 12
s 54
+ 55 2
s 28
* 57 37
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 54
= 44 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 53 72
imp 34 73
all 74
all 75
s 37
+ 77 2
s 44
* 79 12
s 80
= 78 81
imp 82 6
all 83
imp 84 6
* 2 81
+ 86 37
= 4 87
imp 88 6
all 89
imp 90 6
imp 91 6
imp 85 92
imp 93 6
imp 94 6
imp 76 95
imp 96 6
imp 97 6
imp 27 98
imp 99 6
imp 100 6
all 101
imp 102 6
imp 103 6
all 104
imp 105 6
* 4 2
= 107 12
imp 108 6
all 109
imp 110 6
imp 106 111
imp 9 112
all 113
all 114"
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 160 5
imp 174 89
all 175
imp 176 89
imp 104 89
imp 177 178
all 179
all 180
= 1 0
imp 182 89
s 1
= 5 184
imp 185 89
all 186
imp 187 89
imp 183 188
all 189
imp 108 89
= 8 17
imp 192 89
all 193
imp 194 89
imp 191 195
all 196
all 197
imp 178 177
imp 108 199
all 200
all 201
imp 195 104
imp 108 203
all 204
all 205
+ 51 1
= 207 5
imp 208 89
all 209
imp 210 89
imp 211 188
all 212
= 207 6
imp 214 89
all 215
imp 216 89
all 217
s 112
= 7 219
imp 220 89
all 221
imp 222 89
* 219 1
+ 224 5
= 225 17
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
imp 232 89
all 233
imp 234 89
all 235
all 236
* 159 112
s 238
= 7 239
imp 240 89
all 241
imp 242 89
* 239 1
+ 244 5
= 245 127
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
* 1 239
+ 253 5
= 127 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 243 259
imp 260 89
imp 252 261
all 262
all 263
all 264
all 265
imp 261 89
all 267
imp 268 89
all 269
all 270
all 271
= 7 17
imp 273 89
all 274
imp 275 89
imp 191 276
all 277
all 278
s 127
+ 280 1
v n5
s 282
= 281 283
imp 284 89
all 285
imp 286 89
* 280 5
+ 288 112
= 289 282
* 280 1
+ 291 17
= 292 282
imp 293 195
imp 290 294
imp 287 295
all 296
all 297
all 298
all 299
all 300
all 301
= 160 219
imp 303 89
all 304
imp 305 89
+ 224 17
= 307 127
imp 308 89
all 309
imp 310 89
imp 311 89
imp 306 312
imp 313 89
= 225 127
imp 315 89
all 316
imp 317 89
imp 318 89
imp 223 319
imp 320 89
imp 321 104
imp 314 322
all 323
all 324
all 325
all 326
imp 261 252
all 328
all 329
all 330
all 331
* 219 127
s 333
= 160 334
imp 335 89
all 336
imp 337 89
* 1 334
+ 339 17
= 282 340
imp 341 89
all 342
imp 343 89
imp 344 89
imp 338 345
imp 346 89
= 7 334
imp 348 89
all 349
imp 350 89
+ 339 5
= 282 352
imp 353 89
all 354
imp 355 89
imp 356 89
imp 351 357
imp 358 89
imp 359 104
imp 347 360
all 361
all 362
all 363
all 364
all 365
s 51
+ 367 1
* 51 5
s 369
= 368 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 51
= 17 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
v n6
s 384
= 160 385
imp 386 89
all 387
imp 388 89
* 159 5
s 390
+ 391 1
s 159
* 393 112
s 394
= 392 395
imp 396 89
all 397
imp 398 89
* 1 395
+ 400 390
= 127 401
imp 402 89
all 403
imp 404 89
imp 405 89
imp 399 406
imp 407 89
imp 261 408
imp 389 409
all 410
all 411
+ 219 1
s 280
* 414 5
s 415
= 413 416
imp 417 89
all 418
imp 419 89
* 1 416
+ 421 112
= 17 422
imp 423 89
all 424
imp 425 89
imp 426 89
imp 420 427
imp 428 89
imp 429 89
imp 412 430
imp 431 89
imp 432 89
imp 383 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 89
all 439
imp 440 89
v n7
= 160 442
imp 443 89
all 444
imp 445 89
imp 446 409
all 447
all 448
* 283 5
s 450
= 413 451
imp 452 89
all 453
imp 454 89
* 1 451
+ 456 112
= 17 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 455 462
imp 463 89
imp 464 89
imp 449 465
imp 466 89
imp 467 89
imp 383 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
* 159 1
= 5 477
imp 478 89
imp 476 479
imp 480 89
imp 481 89
all 482
imp 483 89
imp 441 484
all 485
all 486
= 17 184
imp 488 89
all 489
= 207 17
imp 491 89
all 492
imp 493 89
hyp
spec 212 5 495
mp 494 496 495
* 112 1
= 498 17
imp 499 89
all 500
imp 501 89
= 160 384
imp 503 89
all 504
imp 505 89
imp 506 409
all 507
all 508
s 288
= 413 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 112
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 509 524
imp 525 89
imp 526 89
imp 383 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
= 17 58
imp 536 89
imp 535 537
imp 538 89
imp 539 89
all 540
= 160 283
imp 542 89
all 543
imp 544 89
imp 545 409
all 546
all 547
s 219
* 549 5
s 550
= 281 551
imp 552 89
all 553
imp 554 89
* 1 551
+ 556 127
= 17 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 555 562
imp 563 89
imp 564 89
imp 548 565
imp 566 89
imp 567 89
imp 383 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
spec 486 1 495
spec 485 5 577
= 160 282
imp 579 89
all 580
imp 581 89
imp 582 409
all 583
all 584
+ 283 1
* 219 5
s 587
= 586 588
imp 589 89
all 590
imp 591 89
* 1 588
+ 593 282
= 17 594
imp 595 89
all 596
imp 597 89
imp 598 89
imp 592 599
imp 600 89
imp 601 89
imp 585 602
imp 603 89
imp 604 89
imp 383 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
subst 613 17 184 495 495
mp 576 578 614
* 127 1
= 616 112
imp 617 89
all 618
imp 619 89
spec 618 1 495
* 127 5
= 622 1
= 1 112
refl 17
law 625
subst 624 17 58 495 626
= 622 64
refl 498
law 629
subst 628 112 6 495 630
subst 623 58 17 627 631
mp 499 621 632
intro 633
intro 634
mp 536 495 495
intro 636
intro 637
mp 538 495 638
intro 639
dne 640
mp 536 635 641
intro 642
mp 535 495 495
intro 644
intro 645
mp 538 495 646
intro 647
dne 648
mp 535 643 649
intro 650
mp 539 651 495
mp 620 495 652
intro 653
gen 654
mp 541 615 655
intro 656
dne 657
mp 502 495 658
intro 659
gen 660
mp 490 497 661
intro 662
dne 663
intro 664
intro 665
gen 666
gen 667
intro 668
v n8
= 160 670
imp 671 89
all 672
imp 673 89
imp 674 409
all 675
all 676
* 385 5
s 678
= 413 679
imp 680 89
all 681
imp 682 89
* 1 679
+ 684 112
= 17 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
imp 692 89
imp 677 693
imp 694 89
imp 695 89
imp 383 696
imp 697 89
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
= 17 224
imp 705 89
imp 704 706
imp 707 89
imp 708 89
all 709
imp 710 89
v n9
= 160 712
imp 713 89
all 714
imp 715 89
imp 716 409
all 717
all 718
s 442
* 720 5
s 721
= 413 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 112
= 17 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
imp 735 89
imp 719 736
imp 737 89
imp 738 89
imp 383 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
= 112 291
imp 748 89
imp 747 749
imp 750 89
imp 751 89
all 752
imp 753 89
* 283 17
s 755
= 7 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 5
= 112 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
imp 769 89
all 770
= 282 254
imp 772 89
all 773
imp 774 89
imp 775 89
imp 243 776
imp 777 89
imp 778 89
all 779
imp 780 89
all 781
spec 271 5 495
spec 782 1 783
spec 269 112 784
v n10
= 160 786
imp 787 89
all 788
imp 789 89
imp 790 409
all 791
all 792
s 670
* 794 5
s 795
= 413 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 112
= 17 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 809 89
imp 793 810
imp 811 89
imp 812 89
imp 383 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
* 283 1
= 127 822
imp 823 89
imp 821 824
imp 825 89
imp 826 89
all 827
imp 828 89
spec 827 1 495
= 127 376
imp 831 89
all 832
imp 833 89
imp 834 89
imp 374 835
imp 836 89
= 384 254
imp 838 89
all 839
imp 840 89
imp 841 89
imp 243 842
imp 843 89
= 384 401
imp 845 89
all 846
imp 847 89
imp 848 89
imp 399 849
imp 850 89
imp 844 851
imp 674 852
all 853
all 854
= 160 679
imp 856 89
all 857
imp 858 89
+ 684 17
= 127 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 859 865
imp 866 89
imp 867 89
imp 855 868
imp 869 89
imp 870 89
imp 837 871
imp 872 89
imp 873 89
all 874
imp 875 89
spec 745 17 495
* 51 17
s 878
= 368 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 51
= 112 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
* 159 127
s 893
= 7 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 5
= 282 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
* 393 127
s 908
= 392 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 390
= 282 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 907 922
imp 446 923
all 924
all 925
imp 926 770
imp 927 89
imp 928 89
imp 892 929
imp 930 89
spec 874 5 495
mp 892 495 495
= 160 720
imp 934 89
all 935
imp 936 89
= 413 794
imp 938 89
all 939
imp 940 89
* 219 282
s 942
= 7 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 5
= 384 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
+ 588 1
* 549 282
s 958
= 957 959
imp 960 89
all 961
imp 962 89
* 1 959
+ 964 587
= 384 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 963 970
imp 971 89
imp 956 972
imp 941 973
s 712
= 160 975
imp 976 89
all 977
imp 978 89
* 159 384
s 980
= 7 981
imp 982 89
all 983
imp 984 89
* 1 981
+ 986 5
= 442 987
imp 988 89
all 989
imp 990 89
imp 991 89
imp 985 992
imp 993 89
* 393 384
s 995
= 392 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 390
= 442 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
imp 994 1009
imp 979 1010
all 1011
spec 1012 5 495
spec 974 1 1013
+ 442 1
= 1015 720
imp 1016 89
all 1017
imp 1018 89
= 413 670
imp 1020 89
all 1021
imp 1022 89
+ 670 1
= 1024 5
imp 1025 89
all 1026
imp 1027 89
= 413 5
imp 1029 89
all 1030
imp 1031 89
imp 1028 1032
imp 1023 1033
= 281 17
imp 1035 89
all 1036
imp 1037 89
= 281 5
imp 1039 89
all 1040
imp 1041 89
imp 108 1042
imp 1038 1043
all 1044
spec 125 6 495
spec 1045 384 1046
spec 1034 385 1047
mp 446 1048 495
spec 102 384 495
mp 1019 1049 1050
mp 937 1014 1051
mp 907 1052 495
intro 1053
intro 1054
gen 1055
gen 1056
mp 926 495 1057
mp 769 1058 495
intro 1059
mp 928 933 1060
intro 1061
mp 931 932 1062
intro 1063
mp 876 877 1064
intro 1065
mp 747 495 1066
+ 451 1
s 283
* 1069 17
s 1070
= 1068 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 450
= 112 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 281 1071
imp 1085 89
all 1086
imp 1087 89
+ 1076 127
= 112 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1095 89
s 385
* 1097 112
s 1098
= 586 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 282
= 127 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
= 7 1099
imp 1113 89
all 1114
imp 1115 89
+ 1104 5
= 127 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
= 127 1
imp 1124 1125
imp 1112 1126
s 720
* 1128 127
s 1129
= 160 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 17
= 282 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
= 7 1130
imp 1144 89
all 1145
imp 1146 89
+ 1135 5
= 282 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1147 1153
imp 1154 89
imp 1155 104
imp 1143 1156
all 1157
= 160 943
imp 1159 89
all 1160
imp 1161 89
+ 948 17
= 384 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1162 1168
imp 1169 89
imp 956 104
imp 1170 1171
all 1172
all 1173
= 442 340
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 338 1179
imp 1180 89
= 442 352
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 351 1186
imp 1187 89
imp 1188 104
imp 1181 1189
all 1190
all 1191
all 1192
spec 365 17 495
spec 1193 5 1194
spec 1174 280 1195
spec 1158 112 1196
spec 1127 291 1197
mp 1096 1198 495
= 586 283
imp 1200 89
all 1201
imp 1202 89
+ 385 1
= 1204 385
imp 1205 89
all 1206
imp 1207 89
* 385 112
s 1209
= 7 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 5
= 127 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
+ 679 1
= 1224 1099
imp 1225 89
all 1226
imp 1227 89
+ 1104 678
= 127 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 1223 1236
imp 1208 1237
imp 937 923
all 1239
spec 1240 127 495
spec 1238 1 1241
spec 92 280 495
mp 1203 1242 1243
mp 769 1244 495
mp 1084 1199 1245
mp 748 1067 1246
intro 1247
mp 751 830 1248
intro 1249
mp 829 495 1250
intro 1251
gen 1252
mp 771 785 1253
intro 1254
dne 1255
intro 1256
mp 429 495 495
intro 1258
intro 1259
mp 431 495 1260
intro 1261
dne 1262
mp 429 1257 1263
intro 1264
mp 412 495 495
intro 1266
intro 1267
mp 431 495 1268
intro 1269
dne 1270
mp 412 1265 1271
intro 1272
mp 432 495 495
intro 1274
intro 1275
mp 434 495 1276
intro 1277
dne 1278
mp 432 1273 1279
intro 1280
mp 383 495 495
intro 1282
intro 1283
mp 434 495 1284
intro 1285
dne 1286
mp 383 1281 1287
intro 1288
mp 435 1289 495
mp 754 495 1290
intro 1291
gen 1292
mp 437 495 1293
intro 1294
dne 1295
mp 711 495 1296
intro 1297
gen 1298
mp 440 495 1299
intro 1300
dne 1301
intro 1302
gen 1303
gen 1304
mp 487 669 1305
intro 1306
* 334 1
+ 1308 5
= 1309 282
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 351 1314
imp 1315 89
+ 1308 17
= 1317 282
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 338 1322
imp 1323 89
* 280 282
s 1325
= 413 1326
imp 1327 89
all 1328
imp 1329 89
* 1326 1
+ 1331 112
= 1332 384
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
= 7 1326
imp 1340 89
all 1341
imp 1342 89
+ 1331 5
= 1344 384
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
= 17 1
imp 1351 1352
imp 1339 1353
* 283 384
s 1355
= 160 1356
imp 1357 89
all 1358
imp 1359 89
* 1356 1
+ 1361 17
= 1362 442
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
= 7 1356
imp 1370 89
all 1371
imp 1372 89
+ 1361 5
= 1374 442
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1373 1379
imp 1380 89
imp 1381 104
imp 1369 1382
all 1383
= 307 670
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 306 1389
imp 1390 89
= 225 670
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 223 1396
imp 1397 89
imp 1398 104
imp 1391 1399
all 1400
all 1401
spec 326 127 495
spec 1402 238 1403
spec 1384 5 1404
spec 1354 1 1405
* 1 1326
+ 1407 5
= 384 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1343 1413
imp 1414 89
imp 1415 1351
* 981 1
+ 1417 5
= 1418 442
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 985 1423
imp 1424 89
imp 994 1425
all 1426
= 670 254
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 243 1432
imp 1433 89
= 245 670
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 243 1439
imp 1440 89
imp 1434 1441
all 1442
all 1443
spec 331 127 495
spec 1444 112 1445
spec 1427 17 1446
spec 1416 5 1447
mp 347 1448 495
mp 1324 1406 1449
spec 1416 1 1447
mp 359 1451 495
mp 1316 1450 1452
intro 1453
intro 1454
gen 1455
gen 1456
gen 1457
gen 1458
gen 1459
mp 366 1307 1460
intro 1461
mp 243 495 495
intro 1463
intro 1464
mp 260 495 1465
intro 1466
dne 1467
mp 243 495 1468
mp 258 495 495
intro 1470
intro 1471
mp 260 495 1472
intro 1473
dne 1474
spec 1319 1 495
* 334 5
+ 1477 17
= 1478 1
= 1 282
refl 127
law 1481
subst 1480 127 254 495 1482
= 1478 42
= 1308 339
spec 66 239 495
spec 1485 1 1486
refl 245
law 1488
subst 1484 244 253 1487 1489
subst 1479 254 127 1483 1490
mp 246 1476 1491
intro 1492
mp 1321 495 1493
intro 1494
gen 1495
mp 257 1475 1496
intro 1497
dne 1498
mp 249 1469 1499
intro 1500
intro 1501
gen 1502
gen 1503
gen 1504
gen 1505
mp 332 1462 1506
intro 1507
imp 293 89
all 1509
= 112 17
+ 288 17
= 289 1512
+ 1 127
+ 1 112
= 1514 1515
= 127 112
imp 1516 1517
+ 1 282
= 1519 13
= 282 5
imp 1520 1521
all 1522
spec 46 112 495
spec 1523 17 1524
spec 1518 288 1525
+ 755 127
= 1527 1
= 384 1
+ 822 112
+ 755 112
= 1530 1531
= 1 5
= 1 17
= 8 112
imp 1535 89
all 1536
imp 1537 89
imp 1538 1352
imp 121 1539
spec 205 5 495
spec 1540 1 1541
= 413 283
imp 1543 89
all 1544
imp 1545 89
= 281 385
imp 1547 89
all 1548
imp 1549 89
+ 450 112
= 1551 384
+ 822 127
= 1553 384
imp 1554 195
imp 1552 1555
imp 1550 1556
= 586 720
imp 1558 89
all 1559
imp 1560 89
+ 678 127
= 1562 442
* 385 1
+ 1564 282
= 1565 442
imp 1566 195
imp 1563 1567
imp 1561 1568
all 1569
= 1204 794
imp 1571 89
all 1572
imp 1573 89
+ 721 282
= 1575 670
* 720 1
+ 1577 17
= 1578 670
imp 1579 195
imp 1576 1580
imp 1574 1581
all 1582
all 1583
= 281 975
imp 1585 89
all 1586
imp 1587 89
+ 795 112
= 1589 712
* 794 1
+ 1591 17
= 1592 712
imp 1593 195
imp 1590 1594
imp 1588 1595
all 1596
all 1597
all 1598
= 289 786
= 292 786
imp 1601 195
imp 1600 1602
imp 287 1603
all 1604
all 1605
all 1606
all 1607
spec 301 282 495
spec 1608 127 1609
spec 1599 17 1610
spec 1584 112 1611
spec 1570 1 1612
spec 1557 5 1613
mp 1546 1614 495
mp 293 1615 495
mp 290 1616 495
mp 108 1542 1617
= 586 385
imp 1619 89
all 1620
imp 1621 89
= 1527 384
= 1530 384
imp 1624 1538
imp 1623 1625
imp 1622 1626
= 1204 720
imp 1628 89
all 1629
imp 1630 89
+ 678 282
= 1632 442
+ 1564 127
= 1634 442
imp 1635 195
imp 1633 1636
imp 1631 1637
all 1638
+ 720 1
= 1640 794
imp 1641 89
all 1642
imp 1643 89
+ 721 384
= 1645 670
imp 1646 1580
imp 1644 1647
all 1648
all 1649
spec 1599 112 1610
spec 1650 17 1651
spec 1639 5 1652
spec 1627 1 1653
mp 287 1654 495
mp 290 1655 495
mp 293 1656 495
mp 195 1618 1657
refl 5
law 1659
subst 1534 5 1 1658 1660
refl 1
law 1662
subst 1533 1 5 1661 1663
refl 1512
law 1665
subst 1532 5 1 1664 1666
= 1 1551
refl 292
law 1669
subst 1668 292 282 495 1670
subst 1529 292 1512 1667 1671
subst 1528 282 1512 1672 495
mp 1513 1526 1673
mp 1511 495 1674
intro 1675
gen 1676
mp 1510 495 1677
intro 1678
dne 1679
mp 37 495 1680
intro 1681
gen 1682
mp 310 495 1683
intro 1684
dne 1685
intro 1686
mp 318 495 495
intro 1688
intro 1689
mp 320 495 1690
intro 1691
dne 1692
mp 318 1687 1693
intro 1694
mp 223 495 495
intro 1696
intro 1697
mp 320 495 1698
intro 1699
dne 1700
mp 223 1695 1701
intro 1702
mp 321 1703 495
intro 1704
mp 311 495 495
intro 1706
intro 1707
mp 313 495 1708
intro 1709
dne 1710
mp 311 1705 1711
intro 1712
mp 306 495 495
intro 1714
intro 1715
mp 313 495 1716
intro 1717
dne 1718
mp 306 1713 1719
intro 1720
mp 314 1721 495
intro 1722
intro 1723
gen 1724
gen 1725
gen 1726
gen 1727
mp 327 1508 1728
intro 1729
s 1527
+ 1731 1
= 1732 1527
imp 1733 89
all 1734
imp 1735 89
spec 172 289 495
+ 1551 1
= 1738 1527
imp 1739 89
all 1740
imp 1741 89
= 1732 1551
imp 1743 89
all 1744
imp 1745 89
+ 1209 282
s 1747
+ 1748 1
* 385 17
+ 1750 127
= 1749 1751
imp 1752 89
all 1753
imp 1754 89
+ 1751 1
= 1756 5
imp 1757 89
all 1758
imp 1759 89
= 1749 5
imp 1761 89
all 1762
imp 1763 89
imp 1760 1764
imp 1755 1765
* 720 127
+ 1767 384
s 1768
+ 1769 1
= 1770 17
imp 1771 89
all 1772
imp 1773 89
= 1770 5
imp 1775 89
all 1776
imp 1777 89
imp 108 1778
imp 1774 1779
all 1780
s 289
spec 125 1782 495
spec 1781 292 1783
spec 1766 289 1784
+ 755 283
+ 1786 1
= 1787 1551
imp 1788 89
all 1789
imp 1790 89
= 1732 1786
imp 1792 89
all 1793
imp 1794 89
+ 1209 385
= 1749 1796
imp 1797 89
all 1798
imp 1799 89
+ 1796 1
= 1801 5
imp 1802 89
all 1803
imp 1804 89
imp 1805 1764
imp 1800 1806
+ 288 280
spec 1781 1808 1783
spec 1807 292 1809
+ 755 280
+ 1811 1
= 1812 1786
imp 1813 89
all 1814
imp 1815 89
= 1732 1811
imp 1817 89
all 1818
imp 1819 89
+ 1209 283
= 1749 1821
imp 1822 89
all 1823
imp 1824 89
+ 1821 1
= 1826 5
imp 1827 89
all 1828
imp 1829 89
imp 1830 1764
imp 1825 1831
+ 288 219
spec 1781 1833 1783
spec 1832 1808 1834
= 1782 1833
= 1731 1
imp 1837 1764
spec 110 1782 495
spec 1838 1833 1839
= 1 1811
addS 288 112
law 1842
refl 1833
law 1844
subst 1841 1833 1782 1843 1845
mp 1836 1840 1846
mp 1820 1835 1847
+ 755 1
= 1849 755
imp 1850 89
all 1851
imp 1852 89
+ 1209 1
= 1854 1209
imp 1855 89
all 1856
imp 1857 89
= 586 5
imp 1859 89
all 1860
imp 1861 89
+ 1209 5
= 1826 1863
imp 1864 89
all 1865
imp 1866 89
imp 1862 1867
imp 1858 1868
+ 1767 1
= 1870 1767
imp 1871 89
all 1872
imp 1873 89
+ 1767 17
+ 1875 1
+ 1767 5
= 1876 1877
imp 1878 89
all 1879
imp 1880 89
imp 108 1881
imp 1874 1882
all 1883
* 794 282
+ 1885 1
= 1886 112
imp 1887 89
all 1888
imp 1889 89
+ 1885 17
+ 1891 1
= 1892 135
imp 1893 89
all 1894
imp 1895 89
imp 108 1896
imp 1890 1897
all 1898
all 1899
spec 144 288 495
spec 1900 288 1901
spec 1884 219 1902
spec 1869 280 1903
spec 92 288 495
mp 1853 1904 1905
mp 287 1906 495
mp 1816 1848 1907
mp 1795 1810 1908
+ 450 1
= 1910 1551
imp 1911 89
all 1912
imp 1913 89
= 1787 450
imp 1915 89
all 1916
imp 1917 89
= 1801 1750
imp 1919 89
all 1920
imp 1921 89
+ 1750 1
= 1923 5
imp 1924 89
all 1925
imp 1926 89
imp 1927 1805
imp 1922 1928
+ 1767 720
+ 1930 1
= 1931 17
imp 1932 89
all 1933
imp 1934 89
= 1931 5
imp 1936 89
all 1937
imp 1938 89
imp 108 1939
imp 1935 1940
all 1941
spec 125 1808 495
spec 1942 291 1943
spec 1929 292 1944
* 283 159
+ 1946 1
= 1947 450
imp 1948 89
all 1949
imp 1950 89
= 1787 1946
imp 1952 89
all 1953
imp 1954 89
* 385 219
= 1801 1956
imp 1957 89
all 1958
imp 1959 89
+ 1956 1
= 1961 5
imp 1962 89
all 1963
imp 1964 89
imp 1965 1805
imp 1960 1966
* 280 6
spec 1942 1968 1943
spec 1967 291 1969
= 1808 1968
= 1786 1
imp 1972 1805
spec 110 1808 495
spec 1973 1968 1974
= 1 1946
mulS 280 5
law 1977
refl 1968
law 1979
subst 1976 1968 1808 1978 1980
mp 1971 1975 1981
mp 1955 1970 1982
= 1961 678
imp 1984 89
all 1985
imp 1986 89
imp 1032 1987
imp 1208 1988
= 1640 720
imp 1990 89
all 1991
imp 1992 89
* 720 17
+ 1994 1
= 1995 721
imp 1996 89
all 1997
imp 1998 89
imp 108 1999
imp 1993 2000
all 2001
+ 794 1
= 2003 112
imp 2004 89
all 2005
imp 2006 89
* 794 17
+ 2008 1
= 2009 148
imp 2010 89
all 2011
imp 2012 89
imp 108 2013
imp 2007 2014
all 2015
all 2016
spec 157 280 495
spec 2017 280 2018
spec 2002 6 2019
spec 1989 1 2020
mp 1203 2021 1243
mp 177 2022 495
mp 1951 1983 2023
mp 1918 1945 2024
= 292 292
spec 1912 17 495
mp 2026 2027 1670
intro 2028
mp 1914 2025 2029
mp 1791 1909 2030
mp 1746 1785 2031
= 292 289
= 1551 1
imp 2034 1760
spec 110 292 495
spec 2035 289 2036
= 1 1527
refl 289
law 2039
subst 2038 289 282 495 2040
subst 2034 282 289 2041 495
mp 2033 2037 2042
mp 1742 2032 2043
mp 1736 1737 2044
intro 2045
imp 195 89
spec 278 1 495
spec 277 5 2048
mp 2047 2049 495
mp 177 2046 2050
intro 2051
dne 2052
intro 2053
intro 2054
intro 2055
gen 2056
gen 2057
gen 2058
gen 2059
gen 2060
gen 2061
mp 302 1730 2062
intro 2063
imp 1533 89
spec 201 1 495
spec 200 5 2066
imp 121 89
imp 2068 1538
spec 197 5 495
spec 2069 1 2070
mp 191 2071 495
mp 195 2067 2072
imp 1352 121
spec 110 5 495
spec 2074 1 2075
subst 1533 1 5 495 1663
mp 104 2076 2077
mp 108 495 2078
intro 2079
mp 2065 2073 2080
intro 2081
gen 2082
gen 2083
mp 279 2064 2084
intro 2085
imp 252 89
all 2087
= 1309 17
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 351 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
* 184 5
spec 236 2099 495
spec 2098 17 2100
imp 359 89
all 2102
imp 2103 89
spec 2102 1 495
imp 1316 359
* 159 282
s 2107
= 7 2108
imp 2109 89
all 2110
imp 2111 89
* 2108 1
+ 2113 5
= 2114 384
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2112 2119
imp 2120 89
* 1 2108
+ 2122 5
= 384 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2112 2128
imp 2129 89
imp 2121 2130
all 2131
= 245 442
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 243 2137
imp 2138 89
= 442 254
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 243 2144
imp 2145 89
imp 2139 2146
all 2147
all 2148
spec 265 112 495
spec 2149 17 2150
spec 2132 5 2151
spec 2106 1 2152
mp 252 2153 495
mp 261 2105 2154
intro 2155
mp 2104 495 2156
intro 2157
gen 2158
mp 2088 2101 2159
intro 2160
dne 2161
gen 2162
gen 2163
gen 2164
mp 272 2086 2165
intro 2166
mp 251 495 1465
intro 2168
dne 2169
mp 243 495 2170
mp 249 495 495
intro 2172
intro 2173
mp 251 495 2174
intro 2175
dne 2176
spec 342 1 495
= 282 1
= 1 1478
subst 2180 245 127 495 1489
subst 2179 245 254 1490 2181
mp 255 2178 2182
intro 2183
mp 344 495 2184
intro 2185
gen 2186
mp 248 2177 2187
intro 2188
dne 2189
mp 258 2171 2190
intro 2191
intro 2192
gen 2193
gen 2194
gen 2195
gen 2196
mp 266 2167 2197
intro 2198
= 225 159
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 223 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 235 2209
all 2210
= 7 159
imp 2212 89
all 2213
imp 2214 89
+ 477 5
= 2216 0
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2215 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
ind 235
+ 58 0
= 2228 0
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 217 2233
imp 2234 89
spec 2224 0 495
spec 217 1 495
mp 217 495 2237
* 184 0
+ 2239 0
= 2240 0
spec 2230 0 495
* 6 0
+ 2243 0
= 2244 1
mul0 184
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
= 7 280
imp 2258 89
all 2259
imp 2260 89
+ 291 5
= 2262 219
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
mp 229 495 495
intro 2273
intro 2274
mp 231 495 2275
intro 2276
dne 2277
= 7 283
imp 2279 89
all 2280
imp 2281 89
+ 822 5
= 2283 280
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2282 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
= 6 219
imp 2294 89
+ 393 1
= 2296 280
imp 2297 89
all 2298
imp 2299 89
+ 291 159
= 2301 219
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
spec 2291 6 495
= 160 280
imp 2310 89
all 2311
imp 2312 89
= 159 1
imp 2314 89
+ 549 1
= 2316 5
imp 2317 89
all 2318
imp 2319 89
imp 2315 2320
imp 1032 2321
spec 201 6 495
spec 2322 219 2323
mp 2313 2324 495
mp 2295 2325 495
mp 2300 495 2326
+ 224 6
= 2328 159
spec 2303 1 495
+ 288 159
= 2331 1
s 225
s 1512
= 2334 184
refl 2333
law 2336
subst 2335 225 17 495 2337
addS 224 5
law 2339
subst 2332 2333 159 2338 2340
mp 2329 2330 2341
intro 2342
mp 2305 2327 2343
intro 2344
mp 2308 2309 2345
intro 2346
mp 2293 495 2347
intro 2348
= 207 280
imp 2350 89
all 2351
imp 2352 89
+ 291 0
= 2354 219
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2353 2359
imp 2360 89
spec 2291 0 495
spec 217 112 495
mp 2353 495 2363
* 219 184
+ 2365 0
= 2366 159
spec 2356 184 495
+ 1968 0
= 2369 1
+ 224 219
= 1808 1
+ 64 1
+ 64 159
= 2373 2374
= 1 280
= 1 159
refl 6
law 2378
subst 2377 6 219 495 2379
refl 219
law 2381
subst 2376 219 6 2380 2382
+ 58 6
refl 2384
law 2385
subst 2375 6 219 2383 2386
subst 2372 2328 159 2341 2387
mulS 219 1
law 2389
add0 2365
law 2391
subst 2370 2365 2371 2390 2392
subst 2370 2371 159 2388 2393
mp 2367 2368 2394
intro 2395
mp 2358 2364 2396
intro 2397
mp 2361 2362 2398
intro 2399
mp 2293 495 2400
intro 2401
mp 2295 2349 2402
intro 2403
dne 2404
mp 2293 495 2405
intro 2406
gen 2407
mp 228 2278 2408
intro 2409
dne 2410
intro 2411
mp 231 495 1698
intro 2413
dne 2414
mp 223 2412 2415
mp 2272 495 2416
intro 2417
gen 2418
mp 234 495 2419
intro 2420
dne 2421
intro 2422
gen 2423
mp 2211 2257 2424
gen 2425
mp 237 2199 2426
intro 2427
imp 97 217
spec 166 0 495
spec 2429 1 2430
spec 97 1 495
mp 97 2431 2432
gen 2433
mp 218 2428 2434
intro 2435
spec 189 1 495
= 0 1
imp 2438 89
imp 211 2439
spec 180 0 495
spec 2440 1 2441
mp 211 2442 495
subst 1533 1 0 495 1663
mp 2438 2443 2444
intro 2445
mp 183 2437 2446
intro 2447
gen 2448
mp 213 2436 2449
intro 2450
= 160 17
imp 2452 89
all 2453
imp 2454 89
spec 172 5 495
= 413 17
imp 2457 89
all 2458
imp 2459 89
imp 108 1032
imp 2460 2461
spec 1045 1 1046
spec 2462 5 2463
imp 1352 89
imp 2465 1032
imp 121 2466
spec 201 5 495
spec 2467 1 2468
mp 108 2469 495
mp 178 2470 495
mp 177 2464 2471
mp 195 2472 495
mp 2455 2456 2473
intro 2474
dne 2475
intro 2476
intro 2477
gen 2478
gen 2479
mp 206 2451 2480
intro 2481
mp 183 2437 495
= 281 112
imp 2484 89
all 2485
imp 2486 89
spec 2485 1 495
+ 280 5
= 2489 1
= 1 133
refl 135
law 2492
subst 2491 135 17 495 2493
subst 624 17 135 2494 626
= 2489 128
subst 1534 5 184 495 1660
+ 51 1515
+ 112 184
+ 127 6
= 1 2500
= 2500 1
+ 112 207
+ 51 5
+ 127 2504
= 2505 1
+ 51 113
+ 127 5
+ 51 2508
= 2509 207
= 128 1514
spec 15 112 495
spec 2511 1 2512
refl 2507
law 2514
subst 2510 113 1515 2513 2515
+ 127 207
+ 51 128
= 2517 2518
+ 282 8
+ 282 1
+ 5 2521
= 2520 2522
all 2523
spec 34 112 495
spec 2524 51 2525
spec 2519 1 2526
subst 2506 2507 2498 2516 2527
= 2500 128
= 6 1
+ 1 51
spec 15 1 495
spec 14 51 2532
+ 5 51
= 1 2534
= 2534 1
+ 1 0
s 2537
+ 5 0
s 2539
= 2540 184
add0 1
law 2542
refl 2538
law 2544
subst 2541 2537 1 2543 2545
addS 1 0
law 2547
subst 2536 2538 184 2546 2548
refl 2531
law 2550
subst 2535 2531 184 2549 2551
subst 2530 2531 207 2533 2552
refl 2499
law 2554
subst 2529 184 207 2553 2555
subst 2502 2503 2498 2528 2556
subst 2501 2499 2498 2557 2555
+ 51 112
+ 2559 1
+ 51 127
+ 2561 5
= 2562 1
+ 2561 1
= 2564 2518
+ 2504 1
+ 51 8
= 2566 2567
all 2568
spec 23 51 495
spec 2569 112 2570
spec 2565 1 2571
subst 2563 2507 2498 2516 2572
= 2489 13
= 280 1
+ 112 51
spec 2511 51 2512
+ 127 51
= 1 2578
= 2578 1
+ 112 0
s 2581
+ 127 0
s 2583
= 2584 184
add0 112
law 2586
refl 2582
law 2588
subst 2585 2581 112 2587 2589
addS 112 0
law 2591
subst 2580 2582 219 2590 2592
refl 2576
law 2594
subst 2579 2576 219 2593 2595
subst 2575 2576 2559 2577 2596
refl 413
law 2598
subst 2574 219 2559 2597 2599
subst 2490 2560 2498 2573 2600
subst 2490 2498 2499 2558 2601
subst 2496 184 5 2497 2602
subst 2490 135 17 2495 2603
mp 2457 2488 2604
intro 2605
mp 2487 495 2606
intro 2607
gen 2608
mp 187 2483 2609
intro 2610
dne 2611
mp 2460 495 2612
intro 2613
= 112 1
= 112 113
= 1 2581
+ 17 0
add0 17
law 2619
refl 2618
law 2621
subst 2617 2618 17 2620 2622
subst 2616 0 1 2444 2623
subst 2615 25 5 495 2624
mp 37 495 2625
intro 2626
dne 2627
mp 2460 495 2628
intro 2629
mp 183 2614 2630
intro 2631
dne 2632
mp 2460 495 2633
intro 2634
gen 2635
mp 107 495 2636
intro 2637
dne 2638
intro 2639
intro 2640
gen 2641
gen 2642
mp 202 2482 2643
intro 2644
imp 177 89
= 8 159
imp 2647 89
all 2648
imp 2649 89
imp 2646 2650
all 2651
imp 197 2652
all 2653
imp 97 89
= 8 0
imp 2656 89
all 2657
imp 2658 89
imp 2655 2659
all 2660
ind 197
mp 97 495 2432
intro 2663
dne 2664
intro 2665
gen 2666
mp 2661 2662 2667
= 25 219
imp 2669 89
all 2670
imp 2671 89
= 8 280
imp 2673 89
all 2674
imp 2675 89
spec 166 1 495
spec 165 17 2677
= 128 5
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
= 8 127
imp 2684 89
all 2685
imp 2686 89
imp 2683 2687
spec 2688 1 495
= 281 6
imp 2690 89
all 2691
imp 2692 89
imp 2682 2693
spec 166 17 495
spec 2694 1 2695
mp 121 2696 495
subst 1042 184 5 2497 2697
mp 2460 495 2698
intro 2699
mp 2068 2689 2700
mp 1538 2678 2701
subst 2676 184 5 2497 2702
mp 2672 495 2703
intro 2704
gen 2705
mp 187 2483 2706
intro 2707
dne 2708
mp 2650 495 2709
intro 2710
= 8 219
imp 2712 89
all 2713
imp 2714 89
spec 97 6 495
subst 2715 0 1 2444 2716
mp 2650 495 2717
intro 2718
mp 183 2711 2719
intro 2720
dne 2721
intro 2722
gen 2723
intro 2724
gen 2725
mp 2654 2668 2726
mp 198 2645 2727
intro 2728
= 184 0
imp 2730 89
= 6 184
imp 2732 89
all 2733
imp 2734 89
imp 2731 2735
imp 189 2736
all 2737
= 0 0
imp 2739 89
= 0 184
imp 2741 89
all 2742
imp 2743 89
imp 2740 2744
ind 189
refl 0
law 2747
mp 2739 495 2748
intro 2749
dne 2750
intro 2751
mp 2745 2746 2752
= 184 184
spec 2733 1 495
refl 184
law 2756
mp 2754 2755 2757
intro 2758
intro 2759
intro 2760
gen 2761
mp 2738 2753 2762
mp 190 2729 2763
intro 2764
mp 177 2464 495
spec 110 1 495
spec 109 5 2767
subst 1534 5 1 495 1660
mp 1533 2768 2769
mp 195 2766 2770
mp 2455 2456 2771
intro 2772
intro 2773
gen 2774
gen 2775
mp 181 2765 2776
intro 2777
nz 1
law 2779
+ 5 184
= 2781 2539
+ 1 6
= 2783 2537
= 6 0
imp 2784 2785
+ 1 159
= 2787 13
= 159 5
imp 2788 2789
all 2790
spec 46 184 495
spec 2791 0 2792
spec 2786 5 2793
+ 17 6
= 2795 1
+ 159 5
= 2797 1
= 1 2618
add0 5
law 2800
refl 2539
law 2802
subst 2799 2539 5 2801 2803
subst 2798 5 2539 2804 495
+ 51 13
= 1 2797
+ 51 17
+ 2808 5
= 2809 1
+ 51 18
= 2811 207
= 25 42
spec 15 5 495
spec 2813 1 2814
refl 2567
law 2816
subst 2812 8 13 2815 2817
+ 2808 1
+ 51 25
= 2819 2820
spec 2569 5 2570
spec 2821 1 2822
subst 2810 2567 2806 2818 2823
= 2797 13
spec 2813 51 2814
+ 17 51
= 1 2827
= 2827 1
s 2618
= 2830 184
refl 2540
law 2832
subst 2831 2539 5 2801 2833
addS 5 0
law 2835
subst 2829 2540 6 2834 2836
refl 2534
law 2838
subst 2828 2534 6 2837 2839
subst 2314 2534 2504 2826 2840
refl 7
law 2842
subst 2825 6 2504 2841 2843
subst 2798 2566 2806 2824 2844
subst 2807 7 2806 2845 2843
+ 5 207
+ 17 2504
= 2848 1
+ 17 207
= 2850 2820
+ 112 8
+ 5 113
= 2852 2853
all 2854
spec 34 5 495
spec 2855 51 2856
spec 2851 1 2857
subst 2849 2567 2806 2818 2858
= 2795 25
refl 2781
law 2861
subst 2860 184 207 2553 2862
subst 2796 2847 2806 2859 2863
subst 2796 2806 7 2846 2864
subst 2796 7 2539 2805 2865
mp 2782 2794 2866
mp 2730 2780 2867
mp 89 495 2868
intro 2869
gen 2870
mp 170 495 2871
intro 2872
dne 2873
intro 2874
gen 2875
mp 173 2778 2876
intro 2877
= 413 159
imp 2879 89
all 2880
imp 2881 89
spec 2880 1 495
+ 219 5
= 2884 184
= 1 135
refl 25
law 2887
subst 2886 25 5 495 2888
subst 1534 5 25 2889 1660
= 2884 1
+ 51 42
s 25
s 135
= 1 2894
= 2894 1
+ 42 51
+ 5 112
+ 2898 51
= 2899 1
+ 1 2808
= 2847 2567
spec 34 1 495
spec 33 51 2903
spec 2902 17 2904
+ 1 2827
+ 5 2576
= 2907 8
= 113 1515
spec 15 17 495
spec 2909 51 2910
refl 2906
law 2912
subst 2908 2827 2808 2911 2913
+ 2898 1
= 2915 2853
spec 23 1 495
spec 22 17 2917
spec 2916 51 2918
subst 2900 2906 2901 2914 2919
subst 2900 2901 2892 2905 2920
s 42
= 1 2899
+ 42 0
s 2924
+ 2898 0
s 2926
= 2927 184
add0 42
law 2929
refl 2925
law 2931
subst 2928 2924 42 2930 2932
addS 42 0
law 2934
subst 2900 2925 2922 2933 2935
refl 2897
law 2937
subst 2923 2897 2922 2936 2938
= 2894 184
spec 2909 1 2910
refl 2893
law 2942
subst 2940 25 42 2941 2943
subst 2896 2922 2897 2939 2944
subst 2896 2897 2892 2921 2945
subst 2895 2893 2892 2946 2943
+ 2559 5
= 2948 1
+ 51 135
= 2950 207
refl 2820
law 2952
subst 2951 25 42 2941 2953
= 2560 2507
spec 2569 17 2570
spec 2955 1 2956
subst 2949 2820 2892 2954 2957
= 2884 13
= 219 1
= 1 2576
= 2576 1
= 2582 184
refl 2830
law 2964
subst 2963 2618 17 2620 2965
addS 17 0
law 2967
subst 2962 2830 159 2966 2968
refl 2827
law 2970
subst 2961 2827 159 2969 2971
subst 2960 2827 2808 2911 2972
refl 160
law 2974
subst 2959 159 2808 2973 2975
subst 2891 2819 2892 2958 2976
subst 2891 2892 2893 2947 2977
subst 2885 25 5 2890 2978
mp 161 2883 2979
intro 2980
mp 2882 495 2981
intro 2982
gen 2983
mp 107 495 2984
intro 2985
dne 2986
intro 2987
gen 2988
gen 2989
mp 167 2878 2990
intro 2991
* 282 112
+ 2993 1
= 2994 146
imp 2995 89
all 2996
imp 2997 89
* 384 127
+ 2999 1
= 3000 2993
imp 3001 89
all 3002
imp 3003 89
* 5 112
+ 3005 616
+ 2993 3006
= 3007 146
spec 3002 3006 495
* 17 127
+ 3010 64
+ 2999 3011
* 1 112
= 3012 3013
+ 282 5
+ 384 17
= 1 3016
refl 3015
law 3018
subst 3017 3015 127 495 3019
subst 1480 127 3015 3020 1482
* 3016 5
+ 3010 3022
+ 2999 3023
* 3016 1
= 3024 3025
= 1 2508
refl 113
law 3028
subst 3027 113 17 495 3029
subst 624 17 113 3030 626
= 3024 1
* 1 282
* 112 282
+ 3005 3034
+ 3033 3035
+ 64 3036
* 3015 113
* 3016 2508
= 1 3039
= 3039 1
+ 5 282
* 3042 1515
+ 17 384
+ 5 127
* 3044 3045
= 3046 1
+ 64 3005
+ 3033 3034
+ 3048 3049
* 5 17
+ 3051 3010
* 5 384
* 127 384
+ 3053 3054
+ 3052 3055
= 3056 1
+ 3005 3049
+ 64 3058
+ 3010 3055
+ 3051 3060
+ 3051 1
= 3061 3062
+ 3053 1
+ 3010 3064
+ 3010 1
+ 3053 3066
= 3065 3067
+ 3034 8
+ 3034 1
+ 5 3070
= 3069 3071
all 3072
spec 34 3005 495
spec 3073 3033 3074
spec 3068 3034 3075
refl 3059
law 3077
subst 3063 3058 3036 3076 3078
+ 3052 1
+ 3051 3066
= 3080 3081
* 17 112
+ 3083 5
+ 3084 1
+ 3083 8
= 3085 3086
all 3087
spec 23 64 495
spec 3088 3005 3089
spec 3082 3049 3090
subst 3057 3059 3037 3079 3091
* 5 1515
* 282 1515
+ 3093 3094
* 17 3045
* 384 3045
+ 3096 3097
= 3098 1
+ 3048 3094
+ 3052 3097
= 3101 3080
= 3097 1
* 282 1
+ 3104 2993
* 384 5
+ 3106 2999
= 3107 1
+ 3033 2993
+ 3053 2999
= 3110 3064
* 384 1
* 1 384
= 3112 3113
spec 66 282 495
spec 3114 112 3115
refl 3109
law 3117
subst 3111 2993 3034 3116 3118
+ 1 2999
= 3107 3120
spec 3114 1 3115
refl 3105
law 3123
subst 3121 3104 3033 3122 3124
subst 3108 3109 3049 3119 3125
* 384 8
+ 3106 3112
= 3127 3128
* 442 8
* 442 5
* 442 1
+ 3131 3132
= 3130 3133
all 3134
spec 74 282 495
spec 3135 1 3136
spec 3129 112 3137
subst 3103 3105 3049 3126 3138
refl 3100
law 3140
subst 3102 3094 3049 3139 3141
+ 1 3097
= 3098 3143
= 3096 1
+ 59 3005
+ 69 3010
+ 1 3010
= 3147 3148
* 1 17
= 70 3150
spec 66 5 495
spec 3151 1 3152
refl 3146
law 3154
subst 3149 59 64 3153 3155
* 112 8
+ 148 498
= 3157 3158
all 3159
spec 74 5 495
spec 3160 1 3161
spec 72 112 3162
subst 3145 3146 3048 3156 3163
refl 3095
law 3165
subst 3144 3093 3048 3164 3166
subst 3099 3100 3050 3142 3167
* 3044 1
+ 70 3112
= 3169 3170
* 135 1
+ 498 59
= 3172 3173
all 3174
spec 80 5 495
spec 3175 282 3176
spec 3171 1515 3177
subst 3047 3095 3050 3168 3178
subst 3047 3050 3037 3092 3179
* 3042 113
* 3044 2508
= 3182 3169
refl 3181
law 3184
subst 3183 113 1515 2513 3185
* 1 2508
= 3039 3187
+ 384 1
+ 1 384
= 3189 3190
spec 15 282 495
spec 3191 5 3192
refl 3038
law 3194
subst 3188 3015 3042 3193 3195
subst 3041 3181 3043 3186 3196
subst 3041 3043 3037 3180 3197
subst 3040 3038 3037 3198 3195
+ 3033 3005
+ 64 3200
+ 3034 3201
+ 3053 3010
+ 3051 3203
+ 3054 3204
= 3205 1
+ 3034 3200
+ 64 3207
+ 3054 3203
+ 3051 3209
= 3210 3062
= 3209 1
+ 3034 3005
+ 3033 3213
+ 3054 3010
+ 3053 3215
= 3216 3064
+ 3054 1
+ 1 3054
= 3218 3219
spec 15 3034 495
spec 3220 3005 3221
refl 3214
law 3223
subst 3217 3213 3035 3222 3224
+ 3054 3064
+ 3053 3218
= 3226 3227
* 282 442
+ 3229 8
+ 3229 1
+ 5 3231
= 3230 3232
all 3233
spec 34 3034 495
spec 3234 3033 3235
spec 3228 3005 3236
subst 3212 3214 3036 3225 3237
refl 3208
law 3239
subst 3211 3207 3036 3238 3240
+ 3054 3062
+ 3051 3218
= 3242 3243
spec 3234 64 3235
spec 3244 3200 3245
subst 3206 3208 3037 3241 3246
* 3015 1
+ 3005 3248
+ 3034 3249
+ 3054 3023
= 3251 3218
= 3023 1
+ 64 3033
+ 3005 3254
+ 3051 3053
+ 3010 3256
= 3257 1
+ 3005 3033
+ 64 3259
+ 3010 3053
+ 3051 3261
= 3262 3062
= 3066 3148
spec 15 3005 495
spec 3264 3033 3265
refl 3260
law 3267
subst 3263 3259 3200 3266 3268
+ 3010 3062
= 3270 3081
spec 3073 64 3074
spec 3271 3033 3272
subst 3258 3260 3201 3269 3273
= 3023 3066
= 3022 1
* 3042 1
* 3044 5
= 3278 1
+ 59 3104
+ 69 3106
= 3281 1
+ 64 3104
+ 3051 3106
= 3284 3062
refl 3283
law 3286
subst 3285 3104 3033 3122 3287
+ 1 3106
= 3281 3289
refl 3280
law 3291
subst 3290 59 64 3153 3292
subst 3282 3283 3254 3288 3293
spec 3171 1 3177
subst 3279 3280 3254 3294 3295
= 3022 64
refl 3248
law 3298
subst 3297 3015 3042 3193 3299
subst 3276 3277 3254 3296 3300
refl 3249
law 3302
subst 3275 3248 3254 3301 3303
subst 3253 3255 3201 3274 3304
refl 3250
law 3306
subst 3252 3249 3201 3305 3307
+ 1 3023
= 3024 3309
+ 2993 3249
refl 3311
law 3312
subst 3310 2993 3034 3116 3313
subst 3032 3250 3202 3308 3314
subst 3032 3202 3037 3247 3315
subst 3032 3037 3038 3199 3316
subst 3026 113 17 3031 3317
subst 3014 3015 127 3021 3318
mp 3008 3009 3319
intro 3320
mp 3004 495 3321
intro 3322
gen 3323
mp 116 495 3324
intro 3325
dne 3326
mp 2998 495 3327
intro 3328
gen 3329
mp 131 495 3330
intro 3331
dne 3332
intro 3333
intro 3334
gen 3335
gen 3336
gen 3337
gen 3338
mp 158 2992 3339
intro 3340
+ 282 112
+ 3342 1
= 3343 133
imp 3344 89
all 3345
imp 3346 89
+ 384 127
+ 3348 1
= 3349 3342
imp 3350 89
all 3351
imp 3352 89
+ 3342 8
= 3354 133
spec 3351 8 495
+ 3348 18
= 3357 1515
+ 3016 1
= 3357 3359
= 3357 1
+ 112 282
+ 5 3362
+ 1 3363
+ 3015 113
+ 3016 2508
= 1 3366
= 3366 1
+ 3042 1515
+ 3044 3045
= 3370 1
+ 1 3362
+ 5 3372
spec 2855 1 2856
spec 32 3362 3374
+ 282 1515
+ 5 3376
+ 384 3045
+ 17 3378
= 3379 25
= 3378 1
+ 1 3342
+ 5 3348
= 3383 8
spec 3191 112 3192
refl 3382
law 3386
subst 3384 3342 3362 3385 3387
+ 384 8
+ 5 3189
= 3389 3390
+ 442 8
+ 5 1015
= 3392 3393
all 3394
spec 34 282 495
spec 3395 1 3396
spec 3391 112 3397
subst 3381 3382 3372 3388 3398
refl 3377
law 3400
subst 3380 3376 3372 3399 3401
+ 3044 1
+ 17 3189
= 3403 3404
+ 135 1
= 3406 2852
all 3407
spec 23 5 495
spec 3408 282 3409
spec 3405 1515 3410
subst 3371 3377 3373 3402 3411
subst 3371 3373 3364 3375 3412
+ 3042 113
+ 3044 2508
= 3415 3403
refl 3414
law 3417
subst 3416 113 1515 2513 3418
+ 1 2508
= 3366 3420
refl 3365
law 3422
subst 3421 3015 3042 3193 3423
subst 3368 3414 3369 3419 3424
subst 3368 3369 3364 3413 3425
subst 3367 3365 3364 3426 3423
+ 3362 13
+ 127 384
+ 5 17
+ 3429 3430
= 3431 1
+ 1 3042
+ 112 3433
+ 5 3044
+ 127 3435
= 3436 1
+ 112 3042
+ 1 3438
+ 127 3044
+ 5 3440
= 3441 8
+ 127 25
+ 17 128
= 3443 3444
spec 2524 5 2525
spec 3445 282 3446
refl 3439
law 3448
subst 3442 3438 3363 3447 3449
+ 127 8
+ 5 128
= 3451 3452
spec 2524 1 2525
spec 3453 3042 3454
subst 3437 3439 3364 3450 3455
+ 282 13
+ 112 3457
+ 384 3430
+ 127 3459
= 3460 128
= 3459 1
+ 1 3015
+ 5 3016
= 3464 8
refl 3463
law 3466
subst 3465 3015 3042 3193 3467
spec 3391 5 3397
subst 3462 3463 3433 3468 3469
refl 3458
law 3471
subst 3461 3457 3433 3470 3472
+ 3429 1
+ 127 3189
= 3474 3475
+ 3015 1
= 3477 2520
all 3478
spec 23 112 495
spec 3479 282 3480
spec 3476 13 3481
subst 3432 3458 3434 3473 3482
subst 3432 3434 3364 3456 3483
+ 3362 8
+ 3429 18
= 3486 3474
refl 3485
law 3488
subst 3487 8 13 2815 3489
+ 1 18
= 3357 3491
refl 3354
law 3493
subst 3492 3342 3362 3385 3494
subst 3361 3485 3428 3490 3495
subst 3361 3428 3364 3484 3496
subst 3361 3364 3365 3427 3497
subst 3360 113 17 3031 3498
subst 3358 3015 127 3021 3499
mp 3355 3356 3500
intro 3501
mp 3353 495 3502
intro 3503
gen 3504
mp 116 495 3505
intro 3506
dne 3507
mp 3347 495 3508
intro 3509
gen 3510
mp 131 495 3511
intro 3512
dne 3513
intro 3514
intro 3515
gen 3516
gen 3517
gen 3518
gen 3519
mp 145 3341 3520
intro 3521
= 128 17
imp 3523 89
all 3524
imp 3525 89
= 2521 112
imp 3527 89
all 3528
imp 3529 89
= 3451 17
spec 3528 8 495
+ 282 18
= 3533 1
= 3533 13
= 1 127
+ 282 17
= 1 3537
refl 2508
law 3539
subst 3538 2508 112 495 3540
refl 112
law 3542
subst 3536 112 2508 3541 3543
+ 1 3045
+ 2508 1
+ 3537 5
= 1 3547
= 3547 1
+ 3045 1
+ 17 282
+ 3551 5
= 3552 1
+ 5 1514
spec 32 127 3374
+ 17 3015
= 3556 25
= 2521 1519
spec 15 127 495
spec 3558 1 3559
refl 3452
law 3561
subst 3557 128 1514 3560 3562
+ 3551 1
+ 17 2521
= 3564 3565
spec 3408 127 3409
spec 3566 1 3567
subst 3553 3452 3554 3563 3568
subst 3553 3554 3545 3555 3569
= 3547 13
spec 3558 5 3559
refl 3546
law 3573
subst 3571 2508 3045 3572 3574
subst 3549 3550 3545 3570 3575
subst 3548 3546 3545 3576 3574
+ 127 13
+ 282 3430
= 3579 1
+ 5 3537
= 3581 8
refl 3420
law 3583
subst 3582 2508 3045 3572 3584
all 3391
spec 34 127 495
spec 3586 1 3587
spec 2523 5 3588
subst 3580 3420 3545 3585 3589
= 3533 2521
refl 3451
law 3592
subst 3591 8 13 2815 3593
subst 3534 3578 3545 3590 3594
subst 3534 3545 3546 3577 3595
subst 3535 2508 112 3544 3596
subst 3534 113 17 3031 3597
mp 3531 3532 3598
intro 3599
mp 3530 495 3600
intro 3601
gen 3602
mp 116 495 3603
intro 3604
dne 3605
mp 3526 495 3606
intro 3607
gen 3608
mp 116 495 3609
intro 3610
dne 3611
intro 3612
intro 3613
gen 3614
gen 3615
gen 3616
mp 126 3522 3617
intro 3618
= 2539 1
spec 106 0 495
= 2618 1
subst 3622 5 1 495 2801
mp 3620 3621 3623
intro 3624
intro 3625
gen 3626
gen 3627
mp 111 3619 3628
intro 3629
= 2531 184
spec 100 51 495
= 1 6
subst 3633 184 207 2553 2757
subst 2536 207 184 3634 2533
mp 3631 3632 3635
intro 3636
gen 3637
mp 103 3630 3638
intro 3639
spec 95 1 495
spec 3 1 495
mp 3 3641 3642
intro 3643
gen 3644
mp 98 3640 3645
intro 3646
= 2537 1
spec 90 0 495
mp 3648 3649 2543
intro 3650
gen 3651
mp 93 3647 3652
intro 3653
* 69 184
* 5 184
* 17 3656
= 3655 3657
imp 84 3658
all 3659
* 59 0
* 1 0
* 5 3662
= 3661 3663
ind 84
* 69 0
= 3666 1
* 5 0
* 17 0
= 3669 70
= 1 3668
mul0 1
law 3672
refl 3662
law 3674
subst 3671 3662 0 3673 3675
refl 3668
law 3677
subst 3670 0 3662 3676 3678
= 1 3669
mul0 5
law 3681
subst 3680 3668 0 3682 3678
subst 2438 3668 3663 3679 3683
mul0 59
law 3685
subst 3667 0 3663 3684 3686
mp 3664 3665 3687
* 112 17
* 3689 6
= 3690 1
+ 82 69
* 3689 5
+ 3693 3689
= 3694 1
+ 83 69
* 112 69
+ 3697 3689
= 3698 1
+ 59 5
* 17 3700
+ 69 17
* 112 3702
= 3703 498
* 17 6
= 1 3705
mulS 5 1
law 3707
refl 3656
law 3709
subst 3706 3656 3700 3708 3710
refl 3701
law 3712
subst 3704 3700 3656 3711 3713
= 1 3703
+ 69 1
* 112 3716
+ 3697 498
= 3717 3718
* 127 8
+ 622 616
= 3720 3721
all 3722
spec 74 17 495
spec 3723 59 3724
spec 3719 5 3725
subst 3715 3701 3696 3726 3713
subst 3699 3701 3657 3714 3727
+ 1 3689
= 3694 3729
refl 3692
law 3731
subst 3730 82 83 495 3732
subst 3695 3696 3657 3728 3733
mulS 69 1
law 3735
subst 3691 3692 3657 3734 3736
intro 3737
gen 3738
mp 3660 3688 3739
gen 3740
gen 3741
mp 87 3654 3742
intro 3743
+ 112 17
* 3745 5
= 3746 1
* 1 18
* 5 3745
= 3749 1
+ 3150 64
+ 3005 3051
= 3752 1
+ 70 64
+ 148 3051
+ 148 1
= 3755 3756
spec 66 1 495
spec 65 5 3758
refl 3754
law 3760
subst 3757 64 59 3759 3761
+ 1 3051
= 3752 3763
spec 65 17 3758
refl 3751
law 3766
subst 3764 3150 70 3765 3767
subst 3753 3754 77 3762 3768
* 5 113
+ 3005 59
= 3770 3771
spec 74 1 495
spec 73 17 3773
spec 3772 5 3774
subst 3750 3751 77 3769 3775
* 3745 1
* 1 3745
= 3777 3778
spec 66 18 495
spec 3779 1 3780
subst 3747 3748 77 3776 3781
gen 3782
gen 3783
gen 3784
mp 81 3744 3785
intro 3786
* 17 2781
* 17 184
+ 69 3789
= 3788 3790
imp 72 3791
all 3792
* 5 2537
+ 59 3668
= 3794 3795
ind 72
* 17 2539
= 3798 1
= 69 1
+ 59 0
+ 69 0
= 3802 3716
refl 3801
law 3804
subst 3803 0 3668 3683 3805
= 1 3802
add0 59
law 3808
subst 3807 3801 59 3809 3805
subst 3800 3801 3795 3806 3810
= 3798 70
refl 3794
law 3813
subst 3812 2537 1 2543 3814
subst 3799 59 3795 3811 3815
mp 3796 3797 3816
* 112 2795
= 3818 1
* 17 9
s 18
* 112 3821
= 3822 1
+ 68 17
* 112 18
+ 3825 112
= 3826 1
+ 71 17
+ 3689 148
+ 3829 112
= 3830 1
+ 70 17
+ 69 3832
+ 148 112
+ 3689 3834
+ 3689 1
= 3835 3836
* 112 6
= 1 3838
mulS 17 1
law 3840
refl 3789
law 3842
subst 3839 3789 3832 3841 3843
refl 3833
law 3845
subst 3837 3832 3789 3844 3846
+ 3829 1
+ 3689 3756
= 3848 3849
* 127 112
+ 3851 5
+ 3852 1
+ 3851 8
= 3853 3854
all 3855
spec 23 69 495
spec 3856 70 3857
spec 3850 17 3858
subst 3831 3833 3790 3847 3859
= 3826 1515
refl 3824
law 3862
subst 3861 68 71 495 3863
subst 3827 3828 3790 3860 3864
mulS 17 8
law 3866
subst 3823 3824 3790 3865 3867
= 3818 498
addS 5 1
law 3870
refl 3788
law 3872
subst 3869 2781 9 3871 3873
subst 3819 3820 3790 3868 3874
intro 3875
gen 3876
mp 3793 3817 3877
gen 3878
gen 3879
mp 75 3787 3880
intro 3881
= 3656 2099
imp 65 3883
all 3884
= 3662 48
ind 65
= 3668 1
* 0 5
= 1 3889
spec 49 1 495
refl 48
law 3892
subst 3890 48 0 3891 3893
subst 3888 0 48 3894 3673
mp 3886 3887 3895
= 3705 1
= 3702 1
+ 64 5
* 6 17
= 1 3900
spec 62 1 495
spec 61 5 3902
refl 2099
law 3904
subst 3901 2099 3899 3903 3905
= 3702 42
refl 3700
law 3908
subst 3907 59 64 495 3909
subst 3898 3899 2099 3906 3910
subst 3897 3700 2099 3911 3708
intro 3912
gen 3913
mp 3885 3896 3914
gen 3915
mp 67 3882 3916
intro 3917
* 6 184
+ 3656 184
= 3919 3920
imp 61 3921
all 3922
+ 3662 0
= 2239 3924
ind 61
= 2243 1
+ 3668 0
= 1 3928
add0 3662
law 3930
refl 3924
law 3932
subst 3929 3924 3662 3931 3933
subst 2438 3662 3924 3934 3676
subst 3927 0 3924 3935 2247
mp 3925 3926 3936
* 159 6
= 3938 1
+ 390 159
= 3940 1
+ 60 6
+ 69 5
+ 3943 159
= 3944 1
+ 60 5
s 3946
+ 3943 17
s 3948
= 3949 1
+ 3700 1
s 3951
+ 3702 5
s 3953
= 3954 1
+ 3700 184
+ 3702 6
= 3957 2783
refl 3956
law 3959
subst 3958 3700 3656 3711 3960
= 1 3957
addS 3700 1
law 3963
subst 3962 3956 3952 3964 3960
subst 3955 3956 3920 3961 3965
= 3949 184
+ 3943 1
+ 3716 5
= 3968 3969
+ 3689 5
+ 3971 1
+ 3836 5
= 3972 3973
all 3974
spec 29 59 495
spec 3975 1 3976
spec 3970 5 3977
refl 3947
law 3979
subst 3967 3946 3951 3978 3980
subst 3950 3952 3920 3966 3981
addS 60 5
law 3983
subst 3945 3947 3920 3982 3984
= 3940 2787
subst 3986 58 60 495 2386
subst 3941 3942 3920 3985 3987
mulS 6 1
law 3989
subst 3939 2384 3920 3988 3990
intro 3991
gen 3992
mp 3923 3937 3993
gen 3994
mp 63 3918 3995
intro 3996
* 51 184
= 3998 184
imp 56 3999
all 4000
* 51 0
= 4002 0
ind 56
mul0 51
law 4005
mp 4003 4004 4006
* 51 6
= 4008 1
+ 55 51
+ 369 51
= 4011 1
+ 55 0
s 4013
+ 369 0
s 4015
= 4016 1
s 55
= 370 184
refl 4018
law 4020
subst 4019 55 1 495 4021
= 4016 184
add0 55
law 4024
refl 4014
law 4026
subst 4023 4013 55 4025 4027
subst 4017 4018 184 4022 4028
addS 55 0
law 4030
subst 4012 4014 184 4029 4031
mulS 51 1
law 4033
subst 4009 4010 184 4032 4034
intro 4035
gen 4036
mp 4001 4007 4037
mp 57 3997 4038
intro 4039
* 5 51
= 4041 1
+ 3662 1
+ 3668 5
= 4044 1
= 4044 13
refl 4043
law 4047
subst 4046 3662 0 3673 4048
subst 4045 2 1 3642 4049
mulS 1 0
law 4051
subst 4042 4043 1 4050 4052
gen 4053
mp 54 4040 4054
intro 4055
* 0 184
= 4057 0
imp 49 4058
all 4059
* 0 0
= 4061 0
ind 49
mul0 0
law 4064
mp 4062 4063 4065
* 0 6
= 4067 1
+ 48 0
+ 3889 0
= 4070 1
add0 48
law 4072
subst 4071 48 0 495 4073
mulS 0 1
law 4075
subst 4068 4069 0 4074 4076
intro 4077
gen 4078
mp 4060 4066 4079
mp 50 4056 4080
intro 4081
= 113 25
imp 4083 1511
= 128 8
= 127 5
imp 4085 4086
all 4087
spec 40 17 495
spec 4088 5 4089
spec 4084 1 4090
= 135 1
= 2898 1
spec 14 5 2532
subst 4093 13 8 4094 495
subst 4092 42 8 4095 2941
mp 36 4091 4096
intro 4097
gen 4098
gen 4099
gen 4100
mp 47 4082 4101
intro 4102
+ 17 184
= 4104 2781
imp 4105 37
imp 38 4106
all 4107
= 2539 2537
imp 4109 104
ind 38
subst 3622 2537 1 2543 495
subst 1352 2539 1 4112 2804
intro 4113
mp 4110 4111 4114
= 2893 9
inj 25 8
law 4117
+ 112 6
= 4119 1
subst 4120 2781 9 3871 495
= 1 4119
addS 17 1
law 4123
refl 4104
law 4125
subst 4122 4104 2893 4124 4126
subst 2896 4104 9 4121 4127
mp 4116 4118 4128
mp 36 495 4129
intro 4130
intro 4131
gen 4132
mp 4108 4115 4133
gen 4134
gen 4135
mp 41 4103 4136
intro 4137
+ 112 18
= 4139 1
+ 3745 5
= 4141 1
+ 3430 1
+ 17 112
+ 4144 1
+ 17 113
= 4145 4146
spec 3408 17 3409
spec 4147 1 4148
= 4141 13
spec 2909 5 2910
refl 19
law 4152
subst 4150 18 3430 4151 4153
subst 4142 4143 31 4149 4154
= 1 4141
+ 3745 1
+ 112 25
= 4157 4158
= 3546 3451
all 4160
spec 23 17 495
spec 4161 5 4162
spec 4159 1 4163
subst 4156 19 20 4164 4153
subst 4140 19 31 4155 4165
gen 4166
gen 4167
gen 4168
mp 35 4138 4169
intro 4170
+ 17 13
+ 135 17
= 1 4173
spec 4161 1 4162
spec 3407 5 4175
refl 26
law 4177
subst 4174 26 4172 4176 4178
= 4139 113
refl 20
law 4181
subst 4180 8 13 2815 4182
subst 4140 4172 26 4179 4183
subst 4142 20 26 4184 4164
gen 4185
gen 4186
gen 4187
mp 30 4171 4188
intro 4189
+ 18 184
+ 17 2781
= 4191 4192
imp 21 4193
all 4194
+ 8 0
+ 5 2537
= 4196 4197
ind 21
+ 18 0
= 4200 1
= 18 25
= 1 2539
refl 2537
law 4204
subst 4203 2537 1 2543 4205
refl 8
law 4207
subst 4202 1 2537 4206 4208
add0 8
law 4210
subst 4201 8 4197 4209 4211
mp 4198 4199 4212
+ 3745 6
= 4214 1
s 19
s 4141
= 4217 1
s 20
s 4139
= 4220 1
+ 17 9
+ 112 3821
= 4223 113
= 1 2795
subst 4225 2781 9 3871 2862
refl 4222
law 4227
subst 4224 9 2781 4226 4228
= 1 4223
addS 17 8
law 4231
subst 4230 4222 4219 4232 4228
subst 4221 4222 4192 4229 4233
= 4217 184
refl 4216
law 4236
subst 4235 19 20 495 4237
subst 4218 4219 4192 4234 4238
addS 18 1
law 4240
subst 4215 4216 4192 4239 4241
intro 4242
gen 4243
mp 4195 4213 4244
gen 4245
gen 4246
mp 24 4190 4247
intro 4248
+ 184 5
= 2781 4250
imp 14 4251
all 4252
= 2537 2
ind 14
+ 0 5
= 1 4256
refl 2
law 4258
subst 4257 2 1 3642 4259
subst 3620 1 2 4260 2543
mp 4254 4255 4261
= 3821 1
s 13
+ 6 17
= 1 4265
spec 11 1 495
spec 10 5 4267
refl 4250
law 4269
subst 4266 4250 4264 4268 4270
= 3821 184
refl 9
law 4273
subst 4272 8 13 495 4274
subst 4263 4264 4250 4271 4275
subst 2796 9 4250 4276 3871
intro 4277
gen 4278
mp 4253 4262 4279
gen 4280
mp 16 4249 4281
intro 4282
+ 6 184
s 2781
= 4284 4285
imp 10 4286
all 4287
+ 184 0
= 4289 2538
ind 10
+ 6 0
= 4292 1
subst 2732 1 2537 4206 2757
add0 184
law 4295
subst 4293 184 2538 4294 4296
mp 4290 4291 4297
+ 159 6
= 4299 1
s 7
s 2797
= 4302 1
s 9
s 3821
= 4305 184
refl 4304
law 4307
subst 4306 9 2781 4226 4308
= 4302 184
refl 4301
law 4311
subst 4310 7 9 495 4312
subst 4303 4304 4285 4309 4313
addS 6 1
law 4315
subst 4300 4301 4285 4314 4316
intro 4317
gen 4318
mp 4288 4298 4319
gen 4320
mp 12 4283 4321
intro 4322
+ 0 184
= 4324 184
imp 3 4325
all 4326
+ 0 0
= 4328 0
ind 3
add0 0
law 4331
mp 4329 4330 4332
+ 0 6
= 4334 1
s 2
s 4256
= 4337 184
refl 4336
law 4339
subst 4338 2 1 495 4340
addS 0 1
law 4342
subst 4335 4336 184 4341 4343
intro 4344
gen 4345
mp 4327 4333 4346
mp 4 4323 4347"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, ((n0 * n2) = n1)))))) :=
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
