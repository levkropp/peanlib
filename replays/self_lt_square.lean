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
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
s 5
+ 11 3
* 5 5
= 12 13
imp 14 7
all 15
imp 16 7
imp 10 17
all 18"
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
= 8 6
imp 73 68
all 74
imp 75 68
all 76
= 5 1
= 25 5
imp 79 68
all 80
imp 81 68
imp 78 82
all 83
all 84
v n3
+ 86 1
= 87 17
imp 88 68
all 89
imp 90 68
= 87 5
imp 92 68
all 93
imp 94 68
imp 82 95
imp 91 96
all 97
all 98
all 99
v n4
+ 101 1
= 102 86
imp 103 68
all 104
imp 105 68
+ 101 17
+ 107 1
+ 86 5
= 108 109
imp 110 68
all 111
imp 112 68
imp 82 113
imp 106 114
all 115
all 116
all 117
all 118
* 101 17
+ 120 1
* 86 5
= 121 122
imp 123 68
all 124
imp 125 68
imp 82 126
imp 106 127
all 128
all 129
all 130
all 131
s 101
+ 133 1
= 134 86
imp 135 68
all 136
imp 137 68
+ 39 1
= 139 17
imp 140 68
all 141
imp 142 68
s 120
+ 144 1
= 145 122
imp 146 68
all 147
imp 148 68
imp 82 149
imp 143 150
imp 138 151
all 152
all 153
all 154
all 155
* 39 5
s 157
+ 158 1
* 5 5
= 159 160
imp 161 68
all 162
imp 163 68
= 7 158
imp 165 68
all 166
imp 167 68
s 17
+ 169 1
* 39 17
s 171
= 170 172
imp 173 68
all 174
imp 175 68
+ 172 1
= 177 5
imp 178 68
all 179
imp 180 68
= 170 5
imp 182 68
all 183
imp 184 68
imp 181 185
imp 176 186
* 1 1
s 86
+ 189 1
= 190 17
imp 191 68
all 192
imp 193 68
= 190 5
imp 195 68
all 196
imp 197 68
imp 82 198
imp 194 199
all 200
s 40
s 1
hyp
spec 99 203 204
spec 201 202 205
spec 187 188 206
= 203 202
= 6 1
imp 209 185
spec 84 203 204
spec 210 202 211
= 1 158
= 158 1
+ 1 39
spec 15 1 204
spec 14 39 216
+ 5 39
= 1 218
= 218 1
+ 1 0
s 221
+ 5 0
s 223
= 224 203
add0 1
law 226
refl 222
law 228
subst 225 221 1 227 229
addS 1 0
law 231
subst 220 222 203 230 232
refl 215
law 234
subst 219 215 203 233 235
= 158 203
spec 41 1 204
refl 202
law 239
subst 237 40 1 238 240
subst 214 203 215 236 241
subst 214 215 139 217 242
subst 213 202 139 243 240
subst 209 215 139 217 236
subst 209 139 202 244 245
mp 208 212 246
mp 168 207 247
+ 160 1
= 249 160
imp 250 68
all 251
imp 252 68
* 17 17
= 177 254
imp 255 68
all 256
imp 257 68
+ 254 1
= 259 5
imp 260 68
all 261
imp 262 68
imp 263 181
imp 258 264
* 39 86
s 266
+ 267 1
= 268 17
imp 269 68
all 270
imp 271 68
= 268 5
imp 273 68
all 274
imp 275 68
imp 82 276
imp 272 277
all 278
spec 99 202 204
spec 279 188 280
spec 265 188 281
= 139 5
imp 283 68
all 284
imp 285 68
s 39
+ 287 1
= 288 5
imp 289 68
all 290
imp 291 68
= 288 17
imp 293 68
all 294
imp 295 68
= 177 54
imp 297 68
all 298
imp 299 68
imp 82 300
imp 143 301
imp 296 302
= 288 86
imp 304 68
all 305
imp 306 68
= 177 122
imp 308 68
all 309
imp 310 68
imp 82 311
imp 143 312
imp 307 313
all 314
all 315
spec 155 39 204
spec 316 1 317
spec 315 1 318
spec 303 1 319
mp 292 320 204
= 139 287
imp 322 68
all 323
imp 324 68
imp 292 286
imp 325 326
imp 82 286
imp 143 328
all 329
spec 99 39 204
spec 330 287 331
spec 327 1 332
spec 76 39 204
mp 325 333 334
mp 292 335 204
mp 286 321 336
spec 71 1 204
mp 71 337 338
mp 164 282 339
= 188 188
= 160 1
imp 342 263
spec 84 188 204
spec 343 188 344
refl 188
law 346
mp 341 345 347
mp 253 340 348
mp 164 248 349
intro 350
gen 351
intro 352
* 133 17
+ 354 1
= 355 122
imp 356 68
all 357
imp 358 68
= 145 354
imp 360 68
all 361
imp 362 68
v n5
* 364 86
s 365
+ 366 1
s 364
* 368 86
= 367 369
imp 370 68
all 371
imp 372 68
+ 369 1
= 374 5
imp 375 68
all 376
imp 377 68
= 367 5
imp 379 68
all 380
imp 381 68
imp 378 382
imp 373 383
v n6
* 385 101
s 386
+ 387 1
= 388 17
imp 389 68
all 390
imp 391 68
= 388 5
imp 393 68
all 394
imp 395 68
imp 82 396
imp 392 397
all 398
* 189 5
s 122
spec 99 401 204
spec 399 400 402
spec 384 55 403
+ 120 39
+ 405 1
= 406 354
imp 407 68
all 408
imp 409 68
= 145 405
imp 411 68
all 412
imp 413 68
+ 365 39
= 367 415
imp 416 68
all 417
imp 418 68
+ 415 1
= 420 5
imp 421 68
all 422
imp 423 68
imp 424 382
imp 419 425
+ 122 39
spec 399 427 402
spec 426 400 428
= 401 427
= 144 1
imp 431 382
spec 84 401 204
spec 432 427 433
* 5 86
+ 39 435
= 1 405
= 405 1
+ 435 39
* 17 101
+ 440 1
+ 1 440
= 441 442
spec 15 435 204
spec 443 39 444
= 405 215
* 101 1
* 1 101
= 447 448
spec 51 86 204
spec 449 5 450
refl 427
law 452
subst 446 122 435 451 453
subst 438 439 436 445 454
subst 437 427 436 455 453
s 435
+ 440 39
= 1 458
= 458 1
+ 435 0
s 461
+ 440 0
s 463
= 464 203
add0 435
law 466
refl 462
law 468
subst 465 461 435 467 469
addS 435 0
law 471
subst 460 462 457 470 472
refl 439
law 474
subst 459 439 457 473 475
= 144 203
refl 401
law 478
subst 477 122 435 451 479
subst 431 457 439 476 480
subst 431 439 436 445 481
subst 431 436 427 456 482
mp 430 434 483
mp 414 429 484
+ 120 17
+ 486 1
= 487 354
imp 488 68
all 489
imp 490 68
= 406 486
imp 492 68
all 493
imp 494 68
+ 365 86
= 420 496
imp 497 68
all 498
imp 499 68
+ 496 1
= 501 5
imp 502 68
all 503
imp 504 68
imp 505 424
imp 500 506
+ 386 39
+ 508 1
= 509 17
imp 510 68
all 511
imp 512 68
= 509 5
imp 514 68
all 515
imp 516 68
imp 82 517
imp 513 518
all 519
+ 122 5
spec 99 427 204
spec 520 521 522
spec 507 400 523
= 121 120
imp 525 68
all 526
imp 527 68
+ 365 1
= 529 365
imp 530 68
all 531
imp 532 68
+ 365 5
= 420 534
imp 535 68
all 536
imp 537 68
imp 286 538
imp 533 539
+ 386 1
= 541 386
imp 542 68
all 543
imp 544 68
+ 386 17
+ 546 1
+ 386 5
= 547 548
imp 549 68
all 550
imp 551 68
imp 82 552
imp 545 553
all 554
v n7
* 556 364
+ 557 1
= 558 86
imp 559 68
all 560
imp 561 68
+ 557 17
+ 563 1
= 564 109
imp 565 68
all 566
imp 567 68
imp 82 568
imp 562 569
all 570
all 571
spec 118 122 204
spec 572 122 573
spec 555 39 574
spec 540 5 575
spec 71 122 204
mp 528 576 577
mp 143 578 204
mp 495 524 579
= 521 400
= 486 1
imp 582 505
spec 84 521 204
spec 583 400 584
+ 5 435
= 1 354
= 354 1
+ 39 86
* 589 5
+ 39 101
* 591 17
= 592 1
+ 157 122
+ 171 120
= 595 1
+ 5 122
+ 17 120
= 598 25
refl 597
law 600
subst 599 122 435 451 601
+ 1 120
= 595 603
spec 41 5 204
refl 594
law 606
subst 604 157 5 605 607
subst 596 597 586 602 608
* 591 1
+ 40 447
= 610 611
+ 39 5
* 613 1
+ 40 44
= 614 615
all 616
spec 65 39 204
spec 617 86 618
spec 612 5 619
subst 593 594 586 609 620
* 1 17
= 354 622
= 133 1
+ 86 39
+ 1 101
= 102 626
spec 15 86 204
spec 627 39 628
+ 101 39
= 1 630
= 630 1
+ 86 0
s 633
+ 101 0
s 635
= 636 203
add0 86
law 638
refl 634
law 640
subst 637 633 86 639 641
addS 86 0
law 643
subst 632 634 189 642 644
refl 625
law 646
subst 631 625 189 645 647
subst 624 625 589 629 648
refl 400
law 650
subst 623 189 589 649 651
subst 588 590 586 621 652
subst 587 400 586 653 651
+ 435 5
spec 443 5 444
+ 1 17
= 486 657
refl 521
law 659
subst 658 122 435 451 660
subst 582 655 586 656 661
subst 582 586 400 654 662
mp 581 585 663
mp 491 580 664
mp 410 485 665
mp 363 404 666
+ 368 1
= 668 101
imp 669 68
all 670
imp 671 68
* 101 5
= 374 673
imp 674 68
all 675
imp 676 68
imp 95 677
imp 672 678
s 385
+ 680 1
= 681 364
imp 682 68
all 683
imp 684 68
* 680 17
+ 686 1
* 364 5
= 687 688
imp 689 68
all 690
imp 691 68
imp 82 692
imp 685 693
all 694
s 556
+ 696 1
= 697 86
imp 698 68
all 699
imp 700 68
* 696 17
+ 702 1
= 703 122
imp 704 68
all 705
imp 706 68
imp 82 707
imp 701 708
all 709
all 710
spec 131 189 204
spec 711 17 712
spec 695 5 713
spec 679 1 714
mp 138 715 204
mp 82 716 204
mp 359 667 717
intro 718
intro 719
intro 720
gen 721
gen 722
gen 723
gen 724
mp 156 353 725
intro 726
= 529 120
imp 728 68
all 729
imp 730 68
= 541 365
imp 732 68
all 733
imp 734 68
+ 435 447
+ 365 736
= 737 120
spec 733 736 204
+ 440 49
+ 386 740
* 1 86
= 741 742
+ 364 5
= 1 364
+ 385 17
= 1 746
refl 744
law 748
subst 747 744 101 204 749
refl 101
law 751
subst 745 101 744 750 752
* 746 5
+ 440 754
+ 386 755
* 746 1
= 756 757
= 1 86
+ 101 5
= 1 760
refl 87
law 762
subst 761 87 17 204 763
refl 17
law 765
subst 759 17 87 764 766
= 756 1
* 1 364
* 86 364
+ 435 770
+ 769 771
+ 49 772
* 744 87
* 746 760
= 1 775
= 775 1
+ 5 364
+ 1 86
* 778 779
+ 17 385
+ 5 101
* 781 782
= 783 1
+ 49 435
+ 769 770
+ 785 786
* 5 17
+ 788 440
* 5 385
* 101 385
+ 790 791
+ 789 792
= 793 1
+ 435 786
+ 49 795
+ 440 792
+ 788 797
+ 788 1
= 798 799
+ 790 1
+ 440 801
+ 790 441
= 802 803
+ 770 8
+ 770 1
+ 5 806
= 805 807
all 808
spec 34 435 204
spec 809 769 810
spec 804 770 811
refl 796
law 813
subst 800 795 772 812 814
+ 789 1
+ 788 441
= 816 817
* 17 86
+ 819 5
+ 820 1
+ 819 8
= 821 822
all 823
spec 23 49 204
spec 824 435 825
spec 818 786 826
subst 794 796 773 815 827
* 5 779
* 364 779
+ 829 830
* 17 782
* 385 782
+ 832 833
= 834 1
+ 785 830
+ 789 833
= 837 816
= 833 1
* 364 1
+ 840 365
* 385 5
+ 842 386
= 843 1
+ 769 365
+ 790 386
= 846 801
* 385 1
* 1 385
= 848 849
spec 51 364 204
spec 850 86 851
refl 845
law 853
subst 847 365 770 852 854
+ 1 386
= 843 856
spec 850 1 851
refl 841
law 859
subst 857 840 769 858 860
subst 844 845 786 855 861
* 385 8
+ 842 848
= 863 864
* 556 8
* 556 5
* 556 1
+ 867 868
= 866 869
all 870
spec 59 364 204
spec 871 1 872
spec 865 86 873
subst 839 841 786 862 874
refl 836
law 876
subst 838 830 786 875 877
+ 1 833
= 834 879
= 832 1
+ 44 435
+ 54 440
= 883 442
= 55 622
spec 51 5 204
spec 885 1 886
refl 882
law 888
subst 884 44 49 887 889
* 86 8
* 86 1
+ 122 892
= 891 893
all 894
spec 59 5 204
spec 895 1 896
spec 57 86 897
subst 881 882 785 890 898
refl 831
law 900
subst 880 829 785 899 901
subst 835 836 787 878 902
* 781 1
+ 55 848
= 904 905
* 109 1
+ 892 44
= 907 908
all 909
spec 65 5 204
spec 910 364 911
spec 906 779 912
subst 784 831 787 903 913
subst 784 787 773 828 914
* 778 87
* 781 760
= 917 904
spec 627 1 628
refl 916
law 920
subst 918 87 779 919 921
* 1 760
= 775 923
+ 385 1
+ 1 385
= 925 926
spec 15 364 204
spec 927 5 928
refl 774
law 930
subst 924 744 778 929 931
subst 777 916 780 922 932
subst 777 780 773 915 933
subst 776 774 773 934 931
+ 769 435
+ 49 936
+ 770 937
+ 790 440
+ 788 939
+ 791 940
= 941 1
+ 770 936
+ 49 943
+ 791 939
+ 788 945
= 946 799
= 945 1
+ 770 435
+ 769 949
+ 791 440
+ 790 951
= 952 801
+ 791 1
+ 1 791
= 954 955
spec 15 770 204
spec 956 435 957
refl 950
law 959
subst 953 949 771 958 960
+ 791 801
+ 790 954
= 962 963
* 364 556
+ 965 8
+ 965 1
+ 5 967
= 966 968
all 969
spec 34 770 204
spec 970 769 971
spec 964 435 972
subst 948 950 772 961 973
refl 944
law 975
subst 947 943 772 974 976
+ 791 799
+ 788 954
= 978 979
spec 970 49 971
spec 980 936 981
subst 942 944 773 977 982
* 744 1
+ 435 984
+ 770 985
+ 791 755
= 987 954
= 755 1
+ 49 769
+ 435 990
+ 788 790
+ 440 992
= 993 1
+ 435 769
+ 49 995
+ 440 790
+ 788 997
= 998 799
spec 443 769 444
refl 996
law 1001
subst 999 995 936 1000 1002
+ 440 799
= 1004 817
spec 809 49 810
spec 1005 769 1006
subst 994 996 937 1003 1007
= 755 441
= 754 1
* 778 1
* 781 5
= 1012 1
+ 44 840
+ 54 842
= 1015 1
+ 49 840
+ 788 842
= 1018 799
refl 1017
law 1020
subst 1019 840 769 858 1021
+ 1 842
= 1015 1023
refl 1014
law 1025
subst 1024 44 49 887 1026
subst 1016 1017 990 1022 1027
spec 906 1 912
subst 1013 1014 990 1028 1029
= 754 49
refl 984
law 1032
subst 1031 744 778 929 1033
subst 1010 1011 990 1030 1034
refl 985
law 1036
subst 1009 984 990 1035 1037
subst 989 991 937 1008 1038
refl 986
law 1040
subst 988 985 937 1039 1041
+ 1 755
= 756 1043
+ 365 985
refl 1045
law 1046
subst 1044 365 770 852 1047
subst 768 986 938 1042 1048
subst 768 938 773 983 1049
subst 768 773 774 935 1050
subst 758 87 17 767 1051
subst 743 744 101 753 1052
mp 738 739 1053
intro 1054
mp 735 204 1055
intro 1056
gen 1057
mp 90 204 1058
intro 1059
dne 1060
mp 731 204 1061
intro 1062
gen 1063
mp 105 204 1064
intro 1065
dne 1066
intro 1067
intro 1068
gen 1069
gen 1070
gen 1071
gen 1072
mp 132 727 1073
intro 1074
+ 364 86
+ 1076 1
= 1077 107
imp 1078 68
all 1079
imp 1080 68
+ 385 101
+ 1082 1
= 1083 1076
imp 1084 68
all 1085
imp 1086 68
+ 1076 8
= 1088 107
spec 1085 8 204
+ 1082 18
= 1091 779
+ 746 1
= 1091 1093
= 1091 1
+ 86 364
+ 5 1096
+ 1 1097
+ 744 87
+ 746 760
= 1 1100
= 1100 1
+ 778 779
+ 781 782
= 1104 1
+ 1 1096
+ 5 1106
+ 86 8
+ 5 87
= 1108 1109
all 1110
spec 34 5 204
spec 1111 1 1112
spec 32 1096 1113
+ 364 779
+ 5 1115
+ 385 782
+ 17 1117
= 1118 25
= 1117 1
+ 1 1076
+ 5 1082
= 1122 8
spec 927 86 928
refl 1121
law 1125
subst 1123 1076 1096 1124 1126
+ 385 8
+ 5 925
= 1128 1129
+ 556 8
+ 556 1
+ 5 1132
= 1131 1133
all 1134
spec 34 364 204
spec 1135 1 1136
spec 1130 86 1137
subst 1120 1121 1106 1127 1138
refl 1116
law 1140
subst 1119 1115 1106 1139 1141
+ 781 1
+ 17 925
= 1143 1144
+ 109 1
= 1146 1108
all 1147
spec 23 5 204
spec 1148 364 1149
spec 1145 779 1150
subst 1105 1116 1107 1142 1151
subst 1105 1107 1098 1114 1152
+ 778 87
+ 781 760
= 1155 1143
refl 1154
law 1157
subst 1156 87 779 919 1158
+ 1 760
= 1100 1160
refl 1099
law 1162
subst 1161 744 778 929 1163
subst 1102 1154 1103 1159 1164
subst 1102 1103 1098 1153 1165
subst 1101 1099 1098 1166 1163
+ 1096 13
+ 101 385
+ 5 17
+ 1169 1170
= 1171 1
+ 1 778
+ 86 1173
+ 5 781
+ 101 1175
= 1176 1
+ 86 778
+ 1 1178
+ 101 781
+ 5 1180
= 1181 8
+ 101 25
+ 17 102
= 1183 1184
+ 364 8
+ 364 1
+ 5 1187
= 1186 1188
all 1189
spec 34 86 204
spec 1190 5 1191
spec 1185 364 1192
refl 1179
law 1194
subst 1182 1178 1097 1193 1195
+ 101 8
+ 5 102
= 1197 1198
spec 1190 1 1191
spec 1199 778 1200
subst 1177 1179 1098 1196 1201
+ 364 13
+ 86 1203
+ 385 1170
+ 101 1205
= 1206 102
= 1205 1
+ 1 744
+ 5 746
= 1210 8
refl 1209
law 1212
subst 1211 744 778 929 1213
spec 1130 5 1137
subst 1208 1209 1173 1214 1215
refl 1204
law 1217
subst 1207 1203 1173 1216 1218
+ 1169 1
+ 101 925
= 1220 1221
+ 744 1
= 1223 1186
all 1224
spec 23 86 204
spec 1225 364 1226
spec 1222 13 1227
subst 1172 1204 1174 1219 1228
subst 1172 1174 1098 1202 1229
+ 1096 8
+ 1169 18
= 1232 1220
= 25 657
spec 15 5 204
spec 1234 1 1235
refl 1231
law 1237
subst 1233 8 13 1236 1238
+ 1 18
= 1091 1240
refl 1088
law 1242
subst 1241 1076 1096 1124 1243
subst 1095 1231 1168 1239 1244
subst 1095 1168 1098 1230 1245
subst 1095 1098 1099 1167 1246
subst 1094 87 17 767 1247
subst 1092 744 101 753 1248
mp 1089 1090 1249
intro 1250
mp 1087 204 1251
intro 1252
gen 1253
mp 90 204 1254
intro 1255
dne 1256
mp 1081 204 1257
intro 1258
gen 1259
mp 105 204 1260
intro 1261
dne 1262
intro 1263
intro 1264
gen 1265
gen 1266
gen 1267
gen 1268
mp 119 1075 1269
intro 1270
= 102 17
imp 1272 68
all 1273
imp 1274 68
= 1187 86
imp 1276 68
all 1277
imp 1278 68
= 1197 17
spec 1277 8 204
+ 364 18
= 1282 1
= 1282 13
= 1 101
+ 364 17
= 1 1286
refl 760
law 1288
subst 1287 760 86 204 1289
refl 86
law 1291
subst 1285 86 760 1290 1292
+ 1 782
+ 760 1
+ 1286 5
= 1 1296
= 1296 1
+ 782 1
+ 17 364
+ 1300 5
= 1301 1
+ 5 626
spec 32 101 1113
+ 17 744
= 1305 25
+ 1 364
= 1187 1307
spec 15 101 204
spec 1308 1 1309
refl 1198
law 1311
subst 1306 102 626 1310 1312
+ 1300 1
+ 17 1187
= 1314 1315
spec 1148 101 1149
spec 1316 1 1317
subst 1302 1198 1303 1313 1318
subst 1302 1303 1294 1304 1319
= 1296 13
spec 1308 5 1309
refl 1295
law 1323
subst 1321 760 782 1322 1324
subst 1298 1299 1294 1320 1325
subst 1297 1295 1294 1326 1324
+ 101 13
+ 364 1170
= 1329 1
+ 5 1286
= 1331 8
refl 1160
law 1333
subst 1332 760 782 1322 1334
all 1130
spec 34 101 204
spec 1336 1 1337
spec 1189 5 1338
subst 1330 1160 1294 1335 1339
= 1282 1187
refl 1197
law 1342
subst 1341 8 13 1236 1343
subst 1283 1328 1294 1340 1344
subst 1283 1294 1295 1327 1345
subst 1284 760 86 1293 1346
subst 1283 87 17 767 1347
mp 1280 1281 1348
intro 1349
mp 1279 204 1350
intro 1351
gen 1352
mp 90 204 1353
intro 1354
dne 1355
mp 1275 204 1356
intro 1357
gen 1358
mp 90 204 1359
intro 1360
dne 1361
intro 1362
intro 1363
gen 1364
gen 1365
gen 1366
mp 100 1271 1367
intro 1368
= 223 1
spec 80 0 204
+ 17 0
= 1372 1
add0 5
law 1374
subst 1373 5 1 204 1375
mp 1370 1371 1376
intro 1377
intro 1378
gen 1379
gen 1380
mp 85 1369 1381
intro 1382
= 215 203
spec 74 39 204
= 1 6
refl 203
law 1387
subst 1386 203 139 245 1388
subst 220 139 203 1389 217
mp 1384 1385 1390
intro 1391
gen 1392
mp 77 1383 1393
intro 1394
= 221 1
spec 69 0 204
mp 1396 1397 227
intro 1398
gen 1399
mp 72 1395 1400
intro 1401
+ 86 17
* 1403 5
= 1404 1
* 1 18
* 5 1403
= 1407 1
+ 622 49
+ 435 788
= 1410 1
+ 55 49
+ 122 788
+ 122 1
= 1413 1414
spec 51 1 204
spec 50 5 1416
refl 1412
law 1418
subst 1415 49 44 1417 1419
+ 1 788
= 1410 1421
spec 50 17 1416
refl 1409
law 1424
subst 1422 622 55 1423 1425
subst 1411 1412 62 1420 1426
* 5 87
+ 435 44
= 1428 1429
spec 59 1 204
spec 58 17 1431
spec 1430 5 1432
subst 1408 1409 62 1427 1433
* 1403 1
* 1 1403
= 1435 1436
spec 51 18 204
spec 1437 1 1438
subst 1405 1406 62 1434 1439
gen 1440
gen 1441
gen 1442
mp 66 1402 1443
intro 1444
+ 5 203
* 17 1446
* 17 203
+ 54 1448
= 1447 1449
imp 57 1450
all 1451
* 5 221
* 5 0
+ 44 1454
= 1453 1455
ind 57
* 17 223
= 1458 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1462 1463
* 17 0
= 1 1465
mul0 5
law 1467
refl 1454
law 1469
subst 1466 1454 0 1468 1470
refl 1461
law 1472
subst 1464 0 1454 1471 1473
= 1 1462
add0 44
law 1476
subst 1475 1461 44 1477 1473
subst 1460 1461 1455 1474 1478
= 1458 55
refl 1453
law 1481
subst 1480 221 1 227 1482
subst 1459 44 1455 1479 1483
mp 1456 1457 1484
+ 17 6
* 86 1486
= 1487 1
* 17 9
s 18
* 86 1490
= 1491 1
+ 53 17
* 86 18
+ 1494 86
= 1495 1
+ 56 17
* 86 17
+ 1498 122
+ 1499 86
= 1500 1
+ 55 17
+ 54 1502
+ 122 86
+ 1498 1504
+ 1498 1
= 1505 1506
* 86 6
= 1 1508
mulS 17 1
law 1510
refl 1448
law 1512
subst 1509 1448 1502 1511 1513
refl 1503
law 1515
subst 1507 1502 1448 1514 1516
+ 1499 1
+ 1498 1414
= 1518 1519
* 101 86
+ 1521 5
+ 1522 1
+ 1521 8
= 1523 1524
all 1525
spec 23 54 204
spec 1526 55 1527
spec 1520 17 1528
subst 1501 1503 1449 1517 1529
= 1495 779
refl 1493
law 1532
subst 1531 53 56 204 1533
subst 1496 1497 1449 1530 1534
mulS 17 8
law 1536
subst 1492 1493 1449 1535 1537
= 1487 892
addS 5 1
law 1540
refl 1447
law 1542
subst 1539 1446 9 1541 1543
subst 1488 1489 1449 1538 1544
intro 1545
gen 1546
mp 1452 1485 1547
gen 1548
gen 1549
mp 60 1445 1550
intro 1551
* 5 203
* 203 5
= 1553 1554
imp 50 1555
all 1556
* 1 0
= 1558 36
ind 50
= 1454 1
* 0 5
= 1 1562
spec 37 1 204
refl 36
law 1565
subst 1563 36 0 1564 1566
mul0 1
law 1568
subst 1561 0 36 1567 1569
mp 1559 1560 1570
* 17 6
= 1572 1
+ 44 5
+ 54 17
= 1575 1
+ 49 5
* 6 17
= 1 1578
spec 47 1 204
spec 46 5 1580
refl 1554
law 1582
subst 1579 1554 1577 1581 1583
= 1575 657
refl 1574
law 1586
subst 1585 44 49 204 1587
subst 1576 1577 1554 1584 1588
mulS 5 1
law 1590
subst 1573 1574 1554 1589 1591
intro 1592
gen 1593
mp 1557 1571 1594
gen 1595
mp 52 1552 1596
intro 1597
* 6 203
+ 1553 203
= 1599 1600
imp 46 1601
all 1602
* 203 0
+ 1558 0
= 1604 1605
ind 46
* 6 0
= 1608 1
= 0 1
+ 1454 0
= 1 1611
add0 1558
law 1613
refl 1605
law 1615
subst 1612 1605 1558 1614 1616
= 1 1454
refl 1558
law 1619
subst 1618 1558 0 1569 1620
subst 1610 1558 1605 1617 1621
mul0 203
law 1623
subst 1609 0 1605 1622 1624
mp 1606 1607 1625
* 169 6
= 1627 1
+ 43 6
* 169 5
+ 1630 169
= 1631 1
+ 45 6
+ 54 5
+ 1634 169
= 1635 1
+ 45 5
s 1637
+ 1634 17
s 1639
= 1640 1
+ 1574 1
s 1642
+ 1575 5
s 1644
= 1645 1
+ 1574 203
+ 1575 6
+ 1 6
= 1648 1649
= 1 1572
refl 1553
law 1652
subst 1651 1553 1574 1591 1653
refl 1647
law 1655
subst 1650 1574 1553 1654 1656
= 1 1648
addS 1574 1
law 1659
subst 1658 1647 1643 1660 1656
subst 1646 1647 1600 1657 1661
= 1640 203
+ 1634 1
+ 1463 5
= 1664 1665
+ 1498 5
+ 1667 1
+ 1506 5
= 1668 1669
all 1670
spec 29 44 204
spec 1671 1 1672
spec 1666 5 1673
refl 1638
law 1675
subst 1663 1637 1642 1674 1676
subst 1641 1643 1600 1662 1677
addS 45 5
law 1679
subst 1636 1638 1600 1678 1680
+ 1 169
= 1631 1682
refl 1629
law 1684
subst 1683 43 45 204 1685
subst 1632 1633 1600 1681 1686
mulS 6 1
law 1688
subst 1628 1629 1600 1687 1689
intro 1690
gen 1691
mp 1603 1626 1692
gen 1693
mp 48 1598 1694
intro 1695
* 39 203
= 1697 203
imp 41 1698
all 1699
* 39 0
= 1701 0
ind 41
mul0 39
law 1704
mp 1702 1703 1705
* 39 6
= 1707 1
+ 40 39
+ 157 39
= 1710 1
+ 40 0
s 1712
+ 157 0
s 1714
= 1715 1
subst 237 40 1 204 240
= 1715 203
add0 40
law 1719
refl 1713
law 1721
subst 1718 1712 40 1720 1722
subst 1716 202 203 1717 1723
addS 40 0
law 1725
subst 1711 1713 203 1724 1726
mulS 39 1
law 1728
subst 1708 1709 203 1727 1729
intro 1730
gen 1731
mp 1700 1706 1732
mp 42 1696 1733
intro 1734
* 0 203
= 1736 0
imp 37 1737
all 1738
* 0 0
= 1740 0
ind 37
mul0 0
law 1743
mp 1741 1742 1744
* 0 6
= 1746 1
+ 36 0
+ 1562 0
= 1749 1
add0 36
law 1751
subst 1750 36 0 204 1752
mulS 0 1
law 1754
subst 1747 1748 0 1753 1755
intro 1756
gen 1757
mp 1739 1745 1758
mp 38 1735 1759
intro 1760
+ 86 18
= 1762 1
+ 1403 5
= 1764 1
+ 1170 1
+ 17 86
+ 1767 1
+ 17 87
= 1768 1769
spec 1148 17 1149
spec 1770 1 1771
= 1764 13
= 87 779
spec 15 17 204
spec 1774 5 1775
refl 19
law 1777
subst 1773 18 1170 1776 1778
subst 1765 1766 31 1772 1779
= 1 1764
+ 1403 1
+ 86 25
= 1782 1783
= 1295 1197
all 1785
spec 23 17 204
spec 1786 5 1787
spec 1784 1 1788
subst 1781 19 20 1789 1778
subst 1763 19 31 1780 1790
gen 1791
gen 1792
gen 1793
mp 35 1761 1794
intro 1795
+ 17 13
+ 109 17
= 1 1798
spec 1786 1 1787
spec 1147 5 1800
refl 26
law 1802
subst 1799 26 1797 1801 1803
= 1762 87
refl 20
law 1806
subst 1805 8 13 1236 1807
subst 1763 1797 26 1804 1808
subst 1765 20 26 1809 1789
gen 1810
gen 1811
gen 1812
mp 30 1796 1813
intro 1814
+ 18 203
+ 17 1446
= 1816 1817
imp 21 1818
all 1819
+ 8 0
+ 5 221
= 1821 1822
ind 21
+ 18 0
= 1825 1
= 18 25
= 1 223
refl 221
law 1829
subst 1828 221 1 227 1830
refl 8
law 1832
subst 1827 1 221 1831 1833
add0 8
law 1835
subst 1826 8 1822 1834 1836
mp 1823 1824 1837
+ 1403 6
= 1839 1
s 19
s 1764
= 1842 1
s 20
s 1762
= 1845 1
+ 17 9
+ 86 1490
= 1848 87
= 1 1486
refl 1446
law 1851
subst 1850 1446 9 1541 1852
refl 1847
law 1854
subst 1849 9 1446 1853 1855
= 1 1848
addS 17 8
law 1858
subst 1857 1847 1844 1859 1855
subst 1846 1847 1817 1856 1860
= 1842 203
refl 1841
law 1863
subst 1862 19 20 204 1864
subst 1843 1844 1817 1861 1865
addS 18 1
law 1867
subst 1840 1841 1817 1866 1868
intro 1869
gen 1870
mp 1820 1838 1871
gen 1872
gen 1873
mp 24 1815 1874
intro 1875
+ 203 5
= 1446 1877
imp 14 1878
all 1879
= 221 2
ind 14
+ 0 5
= 1 1883
spec 3 1 204
refl 2
law 1886
subst 1884 2 1 1885 1887
subst 1370 1 2 1888 227
mp 1881 1882 1889
= 1486 1
= 1490 1
s 13
+ 6 17
= 1 1894
spec 11 1 204
spec 10 5 1896
refl 1877
law 1898
subst 1895 1877 1893 1897 1899
= 1490 203
refl 9
law 1902
subst 1901 8 13 204 1903
subst 1892 1893 1877 1900 1904
subst 1891 9 1877 1905 1541
intro 1906
gen 1907
mp 1880 1890 1908
gen 1909
mp 16 1876 1910
intro 1911
+ 6 203
s 1446
= 1913 1914
imp 10 1915
all 1916
+ 203 0
= 1918 222
ind 10
+ 6 0
= 1921 1
= 6 203
subst 1923 1 221 1831 1388
add0 203
law 1925
subst 1922 203 222 1924 1926
mp 1919 1920 1927
+ 169 6
= 1929 1
s 7
+ 169 5
s 1932
= 1933 1
s 9
s 1490
= 1936 203
refl 1935
law 1938
subst 1937 9 1446 1853 1939
= 1933 203
refl 1931
law 1942
subst 1941 7 9 204 1943
subst 1934 1935 1914 1940 1944
addS 6 1
law 1946
subst 1930 1931 1914 1945 1947
intro 1948
gen 1949
mp 1917 1928 1950
gen 1951
mp 12 1912 1952
intro 1953
+ 0 203
= 1955 203
imp 3 1956
all 1957
+ 0 0
= 1959 0
ind 3
add0 0
law 1962
mp 1960 1961 1963
+ 0 6
= 1965 1
s 2
s 1883
= 1968 203
refl 1967
law 1970
subst 1969 2 1 204 1971
addS 0 1
law 1973
subst 1966 1967 203 1972 1974
intro 1975
gen 1976
mp 1958 1964 1977
mp 4 1954 1978"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (n0 * n0)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ n0) + n1) = (n0 * n0))))) :=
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
