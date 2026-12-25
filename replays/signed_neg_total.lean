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
v n0
* 0 1
z
= 2 3
v n2
+ 5 1
v n3
+ 7 0
= 6 8
bot
imp 9 10
imp 4 11
imp 12 10
imp 13 10
all 14
imp 15 10
imp 16 10
all 17
imp 18 10
all 19
all 20"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
* 0 1
= 39 1
all 40
* 1 0
= 42 1
all 43
s 1
* 0 45
= 46 0
all 47
* 45 0
= 49 0
all 50
* 9 0
* 8 0
+ 53 0
= 52 54
all 55
all 56
* 0 8
= 53 58
all 59
all 60
* 20 11
* 20 8
* 20 0
+ 63 64
= 62 65
all 66
all 67
all 68
* 21 0
+ 64 53
= 70 71
all 72
all 73
all 74
* 63 0
* 20 53
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 28 8
imp 88 83
all 89
imp 90 83
s 20
+ 92 0
= 93 9
imp 94 83
all 95
imp 96 83
imp 91 97
all 98
all 99
= 0 1
imp 101 83
s 0
= 8 103
imp 104 83
all 105
imp 106 83
imp 102 107
all 108
imp 91 83
= 11 20
imp 111 83
all 112
imp 113 83
imp 110 114
all 115
all 116
= 53 1
v n3
+ 119 0
= 120 21
imp 121 83
imp 118 122
imp 123 83
imp 124 83
all 125
imp 126 83
imp 127 83
all 128
imp 129 83
all 130
all 131
hyp
spec 131 0 133
spec 130 8 134
gen 135
gen 136
intro 137
imp 114 83
v n4
+ 140 0
+ 119 8
= 141 142
imp 143 83
imp 118 144
imp 145 83
imp 146 83
all 147
imp 148 83
imp 149 83
all 150
imp 151 83
+ 20 1
= 120 153
imp 154 83
imp 43 155
imp 156 83
imp 157 83
all 158
imp 159 83
spec 150 1 133
+ 8 1
= 28 162
imp 163 83
imp 43 164
imp 165 83
spec 158 0 133
spec 43 0 133
mp 43 133 168
= 142 0
= 0 153
spec 3 8 133
refl 162
law 173
subst 171 162 8 172 174
subst 170 8 162 175 133
mp 163 169 176
intro 177
mp 166 167 178
intro 179
mp 160 161 180
intro 181
mp 152 133 182
mp 83 133 183
intro 184
gen 185
mp 90 133 186
intro 187
dne 188
intro 189
spec 116 0 133
spec 115 8 191
mp 139 192 133
mp 91 190 193
intro 194
spec 150 0 133
= 153 11
imp 197 83
imp 40 198
imp 199 83
spec 125 1 133
spec 40 0 133
mp 40 133 202
+ 119 1
= 204 0
= 0 21
refl 11
law 207
subst 206 11 20 133 208
spec 3 20 133
subst 205 20 11 209 210
mp 197 203 211
intro 212
mp 200 201 213
intro 214
mp 127 196 215
intro 216
mp 152 133 217
mp 83 133 218
intro 219
gen 220
mp 113 133 221
intro 222
dne 223
intro 224
mp 139 195 225
intro 226
dne 227
gen 228
gen 229
mp 132 138 230
intro 231
= 93 8
imp 233 83
all 234
imp 235 83
imp 236 83
= 11 92
imp 238 83
all 239
imp 240 83
imp 237 241
all 242
imp 116 243
all 244
imp 86 83
= 11 1
imp 247 83
all 248
imp 249 83
imp 246 250
all 251
ind 116
spec 86 0 133
mp 86 133 254
intro 255
dne 256
intro 257
gen 258
mp 252 253 259
spec 108 0 133
mp 102 261 133
s 119
= 28 263
imp 264 83
all 265
imp 266 83
s 140
= 11 268
imp 269 83
all 270
imp 271 83
= 0 20
refl 8
law 274
subst 273 8 103 133 275
= 11 119
imp 277 83
all 278
imp 279 83
spec 99 0 133
spec 98 20 281
= 120 8
imp 283 83
all 284
imp 285 83
imp 286 83
= 141 8
imp 288 83
all 289
imp 290 83
imp 291 83
= 11 140
imp 293 83
all 294
imp 295 83
imp 292 296
spec 297 0 133
+ 263 0
= 299 20
imp 300 83
all 301
imp 302 83
+ 268 0
= 304 8
imp 305 83
all 306
imp 307 83
= 304 9
imp 309 83
all 310
imp 311 83
imp 291 312
spec 99 20 133
spec 313 0 314
mp 286 315 133
subst 308 103 8 276 316
mp 303 133 317
intro 318
mp 287 298 319
mp 280 282 320
subst 272 103 8 276 321
mp 267 133 322
intro 323
gen 324
mp 106 262 325
intro 326
dne 327
mp 241 133 328
intro 329
= 11 263
imp 331 83
all 332
imp 333 83
= 0 8
refl 0
law 336
subst 335 0 1 133 337
spec 86 9 133
subst 334 1 0 338 339
mp 241 133 340
intro 341
mp 102 330 342
intro 343
dne 344
intro 345
gen 346
intro 347
gen 348
mp 245 260 349
mp 117 232 350
intro 351
= 103 1
imp 353 83
= 9 103
imp 355 83
all 356
imp 357 83
imp 354 358
imp 108 359
all 360
= 1 1
imp 362 83
= 1 103
imp 364 83
all 365
imp 366 83
imp 363 367
ind 108
refl 1
law 370
mp 362 133 371
intro 372
dne 373
intro 374
mp 368 369 375
= 103 103
spec 356 0 133
refl 103
law 379
mp 377 378 380
intro 381
intro 382
intro 383
gen 384
mp 361 376 385
mp 109 352 386
intro 387
= 299 92
imp 389 83
all 390
imp 391 83
spec 390 0 133
+ 263 8
= 394 103
= 0 142
refl 28
law 397
subst 396 28 8 133 398
subst 273 8 28 399 275
= 394 0
+ 0 20
+ 45 402
s 28
s 142
= 0 405
= 405 0
+ 402 45
+ 8 119
+ 409 45
= 410 0
+ 45 20
+ 0 412
+ 45 0
+ 8 414
+ 45 11
= 415 416
spec 37 0 133
spec 36 45 418
spec 417 20 419
+ 20 45
+ 0 421
+ 119 45
+ 8 423
= 424 11
+ 0 119
= 120 426
spec 18 20 133
spec 427 45 428
refl 422
law 430
subst 425 421 412 429 431
+ 409 0
+ 8 120
= 433 434
spec 26 0 133
spec 25 20 436
spec 435 45 437
subst 411 422 413 432 438
subst 411 413 403 420 439
s 402
= 0 410
+ 402 1
s 443
+ 409 1
s 445
= 446 103
add0 402
law 448
refl 444
law 450
subst 447 443 402 449 451
addS 402 1
law 453
subst 411 444 441 452 454
refl 408
law 456
subst 442 408 441 455 457
= 405 103
spec 427 0 428
refl 404
law 461
subst 459 28 402 460 462
subst 407 441 408 458 463
subst 407 408 403 440 464
subst 406 404 403 465 462
+ 412 0
+ 45 119
+ 468 8
= 469 0
+ 45 28
+ 45 142
= 472 414
refl 471
law 474
subst 473 28 402 460 475
+ 468 0
+ 45 120
= 477 478
+ 45 8
+ 480 0
= 481 416
all 482
spec 26 45 133
spec 483 20 484
spec 479 0 485
subst 470 471 403 476 486
= 394 16
= 263 0
= 0 423
= 423 0
s 153
s 204
= 493 103
add0 20
law 495
refl 492
law 497
subst 494 153 20 496 498
addS 20 1
law 500
subst 491 492 92 499 501
refl 421
law 503
subst 490 421 92 502 504
subst 489 421 412 429 505
refl 93
law 507
subst 488 92 412 506 508
subst 401 467 403 487 509
subst 401 403 404 466 510
subst 395 28 8 400 511
mp 94 393 512
intro 513
mp 392 133 514
intro 515
gen 516
mp 90 133 517
intro 518
dne 519
intro 520
gen 521
gen 522
mp 100 388 523
intro 524
spec 84 0 133
spec 6 0 133
mp 6 526 527
intro 528
gen 529
mp 87 525 530
intro 531
* 63 103
* 8 103
* 20 534
= 533 535
imp 78 536
all 537
* 53 1
* 8 39
= 539 540
ind 78
* 63 1
= 543 0
= 1 0
* 8 1
* 20 1
= 547 64
= 0 546
mul0 0
law 550
refl 39
law 552
subst 549 39 1 551 553
refl 546
law 555
subst 548 1 39 554 556
= 0 547
mul0 8
law 559
subst 558 546 1 560 556
subst 545 546 540 557 561
mul0 53
law 563
subst 544 1 540 562 564
mp 541 542 565
* 119 20
* 567 9
= 568 0
+ 76 63
* 567 8
+ 571 567
= 572 0
+ 77 63
* 119 63
+ 575 567
= 576 0
+ 53 8
* 20 578
+ 63 20
* 119 580
* 119 0
= 581 582
* 20 9
= 0 584
mulS 8 0
law 586
refl 534
law 588
subst 585 534 578 587 589
refl 579
law 591
subst 583 578 534 590 592
= 0 581
+ 63 0
* 119 595
+ 575 582
= 596 597
* 140 11
* 140 8
* 140 0
+ 600 601
= 599 602
all 603
spec 68 20 133
spec 604 53 605
spec 598 8 606
subst 594 579 574 607 592
subst 577 579 535 593 608
+ 0 567
= 572 610
refl 570
law 612
subst 611 76 77 133 613
subst 573 574 535 609 614
mulS 63 0
law 616
subst 569 570 535 615 617
intro 618
gen 619
mp 538 566 620
gen 621
gen 622
mp 81 532 623
intro 624
+ 119 20
* 626 8
= 627 0
* 0 21
* 8 626
= 630 0
* 0 20
+ 632 58
* 8 119
* 8 20
+ 634 635
= 636 0
+ 64 58
* 119 8
+ 639 635
+ 639 0
= 640 641
spec 60 0 133
spec 59 8 643
refl 638
law 645
subst 642 58 53 644 646
+ 0 635
= 636 648
spec 59 20 643
refl 633
law 651
subst 649 632 64 650 652
subst 637 638 71 647 653
* 8 120
+ 634 53
= 655 656
spec 68 0 133
spec 67 20 658
spec 657 8 659
subst 631 633 71 654 660
* 626 0
* 0 626
= 662 663
spec 60 21 133
spec 664 0 665
subst 628 629 71 661 666
gen 667
gen 668
gen 669
mp 75 625 670
intro 671
+ 8 103
* 20 673
* 20 103
+ 63 675
= 674 676
imp 66 677
all 678
* 8 2
+ 53 546
= 680 681
ind 66
* 20 162
= 684 0
= 63 0
+ 53 1
+ 63 1
= 688 595
refl 687
law 690
subst 689 1 546 561 691
= 0 688
add0 53
law 694
subst 693 687 53 695 691
subst 686 687 681 692 696
= 684 64
add0 0
law 699
refl 680
law 701
subst 698 2 0 700 702
subst 685 53 681 697 703
mp 682 683 704
+ 20 9
* 119 706
= 707 0
* 20 12
s 21
* 119 710
= 711 0
+ 62 20
* 119 21
+ 714 119
= 715 0
+ 65 20
+ 567 639
+ 718 119
= 719 0
+ 64 20
+ 63 721
+ 639 119
+ 567 723
+ 567 0
= 724 725
* 119 9
= 0 727
mulS 20 0
law 729
refl 675
law 731
subst 728 675 721 730 732
refl 722
law 734
subst 726 721 675 733 735
+ 718 0
+ 567 641
= 737 738
* 140 119
+ 740 8
+ 741 0
+ 740 11
= 742 743
all 744
spec 26 63 133
spec 745 64 746
spec 739 20 747
subst 720 722 676 736 748
= 715 426
refl 713
law 751
subst 750 62 65 133 752
subst 716 717 676 749 753
mulS 20 11
law 755
subst 712 713 676 754 756
= 707 582
addS 8 0
law 759
refl 674
law 761
subst 758 673 12 760 762
subst 708 709 676 757 763
intro 764
gen 765
mp 679 705 766
gen 767
gen 768
mp 69 672 769
intro 770
* 103 8
= 534 772
imp 59 773
all 774
= 39 42
ind 59
= 546 0
* 1 8
= 0 779
refl 42
law 781
subst 780 42 1 168 782
subst 778 1 42 783 551
mp 776 777 784
= 584 0
= 580 0
+ 58 8
* 9 20
= 0 789
spec 56 0 133
spec 55 8 791
refl 772
law 793
subst 790 772 788 792 794
= 580 402
refl 578
law 797
subst 796 53 58 133 798
subst 787 788 772 795 799
subst 786 578 772 800 587
intro 801
gen 802
mp 775 785 803
gen 804
mp 61 771 805
intro 806
* 9 103
+ 534 103
= 808 809
imp 55 810
all 811
* 103 1
+ 39 1
= 813 814
ind 55
* 9 1
= 817 0
+ 546 1
= 0 819
add0 39
law 821
refl 814
law 823
subst 820 814 39 822 824
subst 545 39 814 825 554
mul0 103
law 827
subst 818 1 814 826 828
mp 815 816 829
* 92 9
= 831 0
+ 52 9
* 92 8
+ 834 92
= 835 0
+ 54 9
+ 63 8
+ 838 92
= 839 0
+ 54 8
s 841
+ 838 20
s 843
= 844 0
+ 578 0
s 846
+ 580 8
s 848
= 849 0
+ 578 103
+ 580 9
+ 0 9
= 852 853
refl 851
law 855
subst 854 578 534 590 856
= 0 852
addS 578 0
law 859
subst 858 851 847 860 856
subst 850 851 809 857 861
= 844 103
+ 838 0
+ 595 8
= 864 865
+ 567 8
+ 867 0
+ 725 8
= 868 869
all 870
spec 32 53 133
spec 871 0 872
spec 866 8 873
refl 842
law 875
subst 863 841 846 874 876
subst 845 847 809 862 877
addS 54 8
law 879
subst 840 842 809 878 880
+ 0 92
= 835 882
refl 833
law 884
subst 883 52 54 133 885
subst 836 837 809 881 886
mulS 9 0
law 888
subst 832 833 809 887 889
intro 890
gen 891
mp 812 830 892
gen 893
mp 57 807 894
intro 895
* 45 103
= 897 103
imp 50 898
all 899
* 45 1
= 901 1
ind 50
mul0 45
law 904
mp 902 903 905
* 45 9
= 907 0
+ 49 45
* 45 8
+ 910 45
= 911 0
+ 49 1
s 913
+ 910 1
s 915
= 916 0
s 49
s 910
= 919 103
refl 918
law 921
subst 920 49 0 133 922
= 916 103
add0 49
law 925
refl 914
law 927
subst 924 913 49 926 928
subst 917 918 103 923 929
addS 49 1
law 931
subst 912 914 103 930 932
mulS 45 0
law 934
subst 908 909 103 933 935
intro 936
gen 937
mp 900 906 938
mp 51 896 939
intro 940
* 8 45
= 942 0
+ 39 0
+ 546 8
= 945 0
= 945 16
refl 944
law 948
subst 947 39 1 551 949
subst 946 5 0 527 950
mulS 0 1
law 952
subst 943 944 0 951 953
gen 954
mp 48 941 955
intro 956
* 1 103
= 958 1
imp 43 959
all 960
* 1 1
= 962 1
ind 43
mul0 1
law 965
mp 963 964 966
* 1 9
= 968 0
+ 42 1
+ 779 1
= 971 0
add0 42
law 973
subst 972 42 1 133 974
mulS 1 0
law 976
subst 969 970 1 975 977
intro 978
gen 979
mp 961 967 980
mp 44 957 981
intro 982
gen 551
mp 41 983 984
intro 985
+ 119 21
= 987 0
+ 626 8
= 989 0
+ 8 20
+ 991 0
+ 20 119
+ 993 0
+ 20 120
= 994 995
+ 142 0
+ 119 11
= 997 998
all 999
spec 26 8 133
spec 1000 20 1001
spec 996 0 1002
= 989 16
spec 427 8 428
refl 22
law 1006
subst 1004 21 991 1005 1007
subst 990 992 34 1003 1008
= 0 989
+ 626 0
+ 119 28
= 1011 1012
+ 140 8
+ 1014 0
+ 140 11
= 1015 1016
all 1017
spec 26 20 133
spec 1018 8 1019
spec 1013 0 1020
subst 1010 22 23 1021 1007
subst 988 22 34 1009 1022
gen 1023
gen 1024
gen 1025
mp 38 986 1026
intro 1027
+ 20 16
+ 142 20
= 0 1030
spec 1018 0 1019
spec 999 8 1032
refl 29
law 1034
subst 1031 29 1029 1033 1035
= 987 120
= 28 402
spec 18 8 133
spec 1038 0 1039
refl 23
law 1041
subst 1037 11 16 1040 1042
subst 988 1029 29 1036 1043
subst 990 23 29 1044 1021
gen 1045
gen 1046
gen 1047
mp 33 1028 1048
intro 1049
+ 21 103
+ 20 673
= 1051 1052
imp 24 1053
all 1054
+ 11 1
+ 8 2
= 1056 1057
ind 24
+ 21 1
= 1060 0
= 21 28
= 0 162
refl 2
law 1064
subst 1063 2 0 700 1065
subst 1062 0 2 1066 208
add0 11
law 1068
subst 1061 11 1057 1067 1069
mp 1058 1059 1070
+ 626 9
= 1072 0
s 22
s 989
= 1075 0
s 23
s 987
= 1078 0
+ 20 12
+ 119 710
= 1081 120
= 0 706
refl 673
law 1084
subst 1083 673 12 760 1085
refl 1080
law 1087
subst 1082 12 673 1086 1088
= 0 1081
addS 20 11
law 1091
subst 1090 1080 1077 1092 1088
subst 1079 1080 1052 1089 1093
= 1075 103
refl 1074
law 1096
subst 1095 22 23 133 1097
subst 1076 1077 1052 1094 1098
addS 21 0
law 1100
subst 1073 1074 1052 1099 1101
intro 1102
gen 1103
mp 1055 1071 1104
gen 1105
gen 1106
mp 27 1050 1107
intro 1108
+ 103 8
= 673 1110
imp 17 1111
all 1112
= 2 5
ind 17
= 162 0
+ 1 8
= 0 1117
refl 5
law 1119
subst 1118 5 0 527 1120
subst 1116 0 5 1121 700
mp 1114 1115 1122
= 706 0
= 710 0
s 16
+ 9 20
= 0 1127
spec 14 0 133
spec 13 8 1129
refl 1110
law 1131
subst 1128 1110 1126 1130 1132
= 710 103
refl 12
law 1135
subst 1134 11 16 133 1136
subst 1125 1126 1110 1133 1137
subst 1124 12 1110 1138 760
intro 1139
gen 1140
mp 1113 1123 1141
gen 1142
mp 19 1109 1143
intro 1144
+ 9 103
s 673
= 1146 1147
imp 13 1148
all 1149
+ 103 1
s 2
= 1151 1152
ind 13
+ 9 1
= 1155 0
subst 355 0 2 1066 380
add0 103
law 1158
subst 1156 103 1152 1157 1159
mp 1153 1154 1160
+ 92 9
= 1162 0
s 10
+ 92 8
s 1165
= 1166 0
s 12
s 710
= 1169 103
refl 1168
law 1171
subst 1170 12 673 1086 1172
= 1166 103
refl 1164
law 1175
subst 1174 10 12 133 1176
subst 1167 1168 1147 1173 1177
addS 9 0
law 1179
subst 1163 1164 1147 1178 1180
intro 1181
gen 1182
mp 1150 1161 1183
gen 1184
mp 15 1145 1185
intro 1186
+ 1 103
= 1188 103
imp 6 1189
all 1190
+ 1 1
= 1192 1
ind 6
add0 1
law 1195
mp 1193 1194 1196
+ 1 9
= 1198 0
s 5
s 1117
= 1201 103
refl 1200
law 1203
subst 1202 5 0 133 1204
addS 1 0
law 1206
subst 1199 1200 103 1205 1207
intro 1208
gen 1209
mp 1191 1197 1210
mp 7 1187 1211
intro 1212
gen 700
mp 4 1213 1214"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((((n2 * n3) = 0) → (((n1 + n3) = (n0 + n2)) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((n2 * n3) = 0) ∧ ((n1 + n3) = (n0 + n2))))))) :=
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
