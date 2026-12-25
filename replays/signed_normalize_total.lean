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
v n3
+ 5 1
v n2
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
imp 114 83
hyp
= 53 1
v n4
+ 121 0
v n3
+ 123 8
= 122 124
imp 125 83
imp 120 126
imp 127 83
imp 128 83
all 129
imp 130 83
imp 131 83
all 132
imp 133 83
+ 123 0
+ 20 1
= 135 136
imp 137 83
imp 43 138
imp 139 83
imp 140 83
all 141
imp 142 83
spec 132 1 119
+ 8 1
= 28 145
imp 146 83
imp 43 147
imp 148 83
spec 141 0 119
spec 43 0 119
mp 43 119 151
= 124 0
= 0 136
spec 3 8 119
refl 145
law 156
subst 154 145 8 155 157
subst 153 8 145 158 119
mp 146 152 159
intro 160
mp 149 150 161
intro 162
mp 143 144 163
intro 164
mp 134 119 165
mp 83 119 166
intro 167
gen 168
mp 90 119 169
intro 170
dne 171
intro 172
spec 116 0 119
spec 115 8 174
mp 118 175 119
mp 91 173 176
intro 177
= 135 21
imp 179 83
imp 120 180
imp 181 83
imp 182 83
all 183
imp 184 83
spec 132 0 119
= 136 11
imp 187 83
imp 40 188
imp 189 83
spec 183 1 119
spec 40 0 119
mp 40 119 192
+ 123 1
= 194 0
= 0 21
refl 11
law 197
subst 196 11 20 119 198
spec 3 20 119
subst 195 20 11 199 200
mp 187 193 201
intro 202
mp 190 191 203
intro 204
mp 185 186 205
intro 206
mp 134 119 207
mp 83 119 208
intro 209
gen 210
mp 113 119 211
intro 212
dne 213
intro 214
mp 118 178 215
intro 216
dne 217
gen 218
gen 219
intro 220
= 93 8
imp 222 83
all 223
imp 224 83
imp 225 83
= 11 92
imp 227 83
all 228
imp 229 83
imp 226 230
all 231
imp 116 232
all 233
imp 86 83
= 11 1
imp 236 83
all 237
imp 238 83
imp 235 239
all 240
ind 116
spec 86 0 119
mp 86 119 243
intro 244
dne 245
intro 246
gen 247
mp 241 242 248
spec 108 0 119
mp 102 250 119
s 123
= 28 252
imp 253 83
all 254
imp 255 83
s 121
= 11 257
imp 258 83
all 259
imp 260 83
= 0 20
refl 8
law 263
subst 262 8 103 119 264
= 11 123
imp 266 83
all 267
imp 268 83
spec 99 0 119
spec 98 20 270
= 135 8
imp 272 83
all 273
imp 274 83
imp 275 83
= 122 8
imp 277 83
all 278
imp 279 83
imp 280 83
= 11 121
imp 282 83
all 283
imp 284 83
imp 281 285
spec 286 0 119
+ 252 0
= 288 20
imp 289 83
all 290
imp 291 83
+ 257 0
= 293 8
imp 294 83
all 295
imp 296 83
= 293 9
imp 298 83
all 299
imp 300 83
imp 280 301
spec 99 20 119
spec 302 0 303
mp 275 304 119
subst 297 103 8 265 305
mp 292 119 306
intro 307
mp 276 287 308
mp 269 271 309
subst 261 103 8 265 310
mp 256 119 311
intro 312
gen 313
mp 106 251 314
intro 315
dne 316
mp 230 119 317
intro 318
= 11 252
imp 320 83
all 321
imp 322 83
= 0 8
refl 0
law 325
subst 324 0 1 119 326
spec 86 9 119
subst 323 1 0 327 328
mp 230 119 329
intro 330
mp 102 319 331
intro 332
dne 333
intro 334
gen 335
intro 336
gen 337
mp 234 249 338
mp 117 221 339
intro 340
= 103 1
imp 342 83
= 9 103
imp 344 83
all 345
imp 346 83
imp 343 347
imp 108 348
all 349
= 1 1
imp 351 83
= 1 103
imp 353 83
all 354
imp 355 83
imp 352 356
ind 108
refl 1
law 359
mp 351 119 360
intro 361
dne 362
intro 363
mp 357 358 364
= 103 103
spec 345 0 119
refl 103
law 368
mp 366 367 369
intro 370
intro 371
intro 372
gen 373
mp 350 365 374
mp 109 341 375
intro 376
= 288 92
imp 378 83
all 379
imp 380 83
spec 379 0 119
+ 252 8
= 383 103
= 0 124
refl 28
law 386
subst 385 28 8 119 387
subst 262 8 28 388 264
= 383 0
+ 0 20
+ 45 391
s 28
s 124
= 0 394
= 394 0
+ 391 45
+ 8 123
+ 398 45
= 399 0
+ 45 20
+ 0 401
+ 45 0
+ 8 403
+ 45 11
= 404 405
spec 37 0 119
spec 36 45 407
spec 406 20 408
+ 20 45
+ 0 410
+ 123 45
+ 8 412
= 413 11
+ 0 123
= 135 415
spec 18 20 119
spec 416 45 417
refl 411
law 419
subst 414 410 401 418 420
+ 398 0
+ 8 135
= 422 423
spec 26 0 119
spec 25 20 425
spec 424 45 426
subst 400 411 402 421 427
subst 400 402 392 409 428
s 391
= 0 399
+ 391 1
s 432
+ 398 1
s 434
= 435 103
add0 391
law 437
refl 433
law 439
subst 436 432 391 438 440
addS 391 1
law 442
subst 400 433 430 441 443
refl 397
law 445
subst 431 397 430 444 446
= 394 103
spec 416 0 417
refl 393
law 450
subst 448 28 391 449 451
subst 396 430 397 447 452
subst 396 397 392 429 453
subst 395 393 392 454 451
+ 401 0
+ 45 123
+ 457 8
= 458 0
+ 45 28
+ 45 124
= 461 403
refl 460
law 463
subst 462 28 391 449 464
+ 457 0
+ 45 135
= 466 467
+ 45 8
+ 469 0
= 470 405
all 471
spec 26 45 119
spec 472 20 473
spec 468 0 474
subst 459 460 392 465 475
= 383 16
= 252 0
= 0 412
= 412 0
s 136
s 194
= 482 103
add0 20
law 484
refl 481
law 486
subst 483 136 20 485 487
addS 20 1
law 489
subst 480 481 92 488 490
refl 410
law 492
subst 479 410 92 491 493
subst 478 410 401 418 494
refl 93
law 496
subst 477 92 401 495 497
subst 390 456 392 476 498
subst 390 392 393 455 499
subst 384 28 8 389 500
mp 94 382 501
intro 502
mp 381 119 503
intro 504
gen 505
mp 90 119 506
intro 507
dne 508
intro 509
gen 510
gen 511
mp 100 377 512
intro 513
spec 84 0 119
spec 6 0 119
mp 6 515 516
intro 517
gen 518
mp 87 514 519
intro 520
* 63 103
* 8 103
* 20 523
= 522 524
imp 78 525
all 526
* 53 1
* 8 39
= 528 529
ind 78
* 63 1
= 532 0
= 1 0
* 8 1
* 20 1
= 536 64
= 0 535
mul0 0
law 539
refl 39
law 541
subst 538 39 1 540 542
refl 535
law 544
subst 537 1 39 543 545
= 0 536
mul0 8
law 548
subst 547 535 1 549 545
subst 534 535 529 546 550
mul0 53
law 552
subst 533 1 529 551 553
mp 530 531 554
* 123 20
* 556 9
= 557 0
+ 76 63
* 556 8
+ 560 556
= 561 0
+ 77 63
* 123 63
+ 564 556
= 565 0
+ 53 8
* 20 567
+ 63 20
* 123 569
* 123 0
= 570 571
* 20 9
= 0 573
mulS 8 0
law 575
refl 523
law 577
subst 574 523 567 576 578
refl 568
law 580
subst 572 567 523 579 581
= 0 570
+ 63 0
* 123 584
+ 564 571
= 585 586
* 121 11
* 121 8
* 121 0
+ 589 590
= 588 591
all 592
spec 68 20 119
spec 593 53 594
spec 587 8 595
subst 583 568 563 596 581
subst 566 568 524 582 597
+ 0 556
= 561 599
refl 559
law 601
subst 600 76 77 119 602
subst 562 563 524 598 603
mulS 63 0
law 605
subst 558 559 524 604 606
intro 607
gen 608
mp 527 555 609
gen 610
gen 611
mp 81 521 612
intro 613
+ 123 20
* 615 8
= 616 0
* 0 21
* 8 615
= 619 0
* 0 20
+ 621 58
* 8 123
* 8 20
+ 623 624
= 625 0
+ 64 58
* 123 8
+ 628 624
+ 628 0
= 629 630
spec 60 0 119
spec 59 8 632
refl 627
law 634
subst 631 58 53 633 635
+ 0 624
= 625 637
spec 59 20 632
refl 622
law 640
subst 638 621 64 639 641
subst 626 627 71 636 642
* 8 135
+ 623 53
= 644 645
spec 68 0 119
spec 67 20 647
spec 646 8 648
subst 620 622 71 643 649
* 615 0
* 0 615
= 651 652
spec 60 21 119
spec 653 0 654
subst 617 618 71 650 655
gen 656
gen 657
gen 658
mp 75 614 659
intro 660
+ 8 103
* 20 662
* 20 103
+ 63 664
= 663 665
imp 66 666
all 667
* 8 2
+ 53 535
= 669 670
ind 66
* 20 145
= 673 0
= 63 0
+ 53 1
+ 63 1
= 677 584
refl 676
law 679
subst 678 1 535 550 680
= 0 677
add0 53
law 683
subst 682 676 53 684 680
subst 675 676 670 681 685
= 673 64
add0 0
law 688
refl 669
law 690
subst 687 2 0 689 691
subst 674 53 670 686 692
mp 671 672 693
+ 20 9
* 123 695
= 696 0
* 20 12
s 21
* 123 699
= 700 0
+ 62 20
* 123 21
+ 703 123
= 704 0
+ 65 20
+ 556 628
+ 707 123
= 708 0
+ 64 20
+ 63 710
+ 628 123
+ 556 712
+ 556 0
= 713 714
* 123 9
= 0 716
mulS 20 0
law 718
refl 664
law 720
subst 717 664 710 719 721
refl 711
law 723
subst 715 710 664 722 724
+ 707 0
+ 556 630
= 726 727
* 121 123
+ 729 8
+ 730 0
+ 729 11
= 731 732
all 733
spec 26 63 119
spec 734 64 735
spec 728 20 736
subst 709 711 665 725 737
= 704 415
refl 702
law 740
subst 739 62 65 119 741
subst 705 706 665 738 742
mulS 20 11
law 744
subst 701 702 665 743 745
= 696 571
addS 8 0
law 748
refl 663
law 750
subst 747 662 12 749 751
subst 697 698 665 746 752
intro 753
gen 754
mp 668 694 755
gen 756
gen 757
mp 69 661 758
intro 759
* 103 8
= 523 761
imp 59 762
all 763
= 39 42
ind 59
= 535 0
* 1 8
= 0 768
refl 42
law 770
subst 769 42 1 151 771
subst 767 1 42 772 540
mp 765 766 773
= 573 0
= 569 0
+ 58 8
* 9 20
= 0 778
spec 56 0 119
spec 55 8 780
refl 761
law 782
subst 779 761 777 781 783
= 569 391
refl 567
law 786
subst 785 53 58 119 787
subst 776 777 761 784 788
subst 775 567 761 789 576
intro 790
gen 791
mp 764 774 792
gen 793
mp 61 760 794
intro 795
* 9 103
+ 523 103
= 797 798
imp 55 799
all 800
* 103 1
+ 39 1
= 802 803
ind 55
* 9 1
= 806 0
+ 535 1
= 0 808
add0 39
law 810
refl 803
law 812
subst 809 803 39 811 813
subst 534 39 803 814 543
mul0 103
law 816
subst 807 1 803 815 817
mp 804 805 818
* 92 9
= 820 0
+ 52 9
* 92 8
+ 823 92
= 824 0
+ 54 9
+ 63 8
+ 827 92
= 828 0
+ 54 8
s 830
+ 827 20
s 832
= 833 0
+ 567 0
s 835
+ 569 8
s 837
= 838 0
+ 567 103
+ 569 9
+ 0 9
= 841 842
refl 840
law 844
subst 843 567 523 579 845
= 0 841
addS 567 0
law 848
subst 847 840 836 849 845
subst 839 840 798 846 850
= 833 103
+ 827 0
+ 584 8
= 853 854
+ 556 8
+ 856 0
+ 714 8
= 857 858
all 859
spec 32 53 119
spec 860 0 861
spec 855 8 862
refl 831
law 864
subst 852 830 835 863 865
subst 834 836 798 851 866
addS 54 8
law 868
subst 829 831 798 867 869
+ 0 92
= 824 871
refl 822
law 873
subst 872 52 54 119 874
subst 825 826 798 870 875
mulS 9 0
law 877
subst 821 822 798 876 878
intro 879
gen 880
mp 801 819 881
gen 882
mp 57 796 883
intro 884
* 45 103
= 886 103
imp 50 887
all 888
* 45 1
= 890 1
ind 50
mul0 45
law 893
mp 891 892 894
* 45 9
= 896 0
+ 49 45
* 45 8
+ 899 45
= 900 0
+ 49 1
s 902
+ 899 1
s 904
= 905 0
s 49
s 899
= 908 103
refl 907
law 910
subst 909 49 0 119 911
= 905 103
add0 49
law 914
refl 903
law 916
subst 913 902 49 915 917
subst 906 907 103 912 918
addS 49 1
law 920
subst 901 903 103 919 921
mulS 45 0
law 923
subst 897 898 103 922 924
intro 925
gen 926
mp 889 895 927
mp 51 885 928
intro 929
* 8 45
= 931 0
+ 39 0
+ 535 8
= 934 0
= 934 16
refl 933
law 937
subst 936 39 1 540 938
subst 935 5 0 516 939
mulS 0 1
law 941
subst 932 933 0 940 942
gen 943
mp 48 930 944
intro 945
* 1 103
= 947 1
imp 43 948
all 949
* 1 1
= 951 1
ind 43
mul0 1
law 954
mp 952 953 955
* 1 9
= 957 0
+ 42 1
+ 768 1
= 960 0
add0 42
law 962
subst 961 42 1 119 963
mulS 1 0
law 965
subst 958 959 1 964 966
intro 967
gen 968
mp 950 956 969
mp 44 946 970
intro 971
gen 540
mp 41 972 973
intro 974
+ 123 21
= 976 0
+ 615 8
= 978 0
+ 8 20
+ 980 0
+ 20 123
+ 982 0
+ 20 135
= 983 984
+ 124 0
+ 123 11
= 986 987
all 988
spec 26 8 119
spec 989 20 990
spec 985 0 991
= 978 16
spec 416 8 417
refl 22
law 995
subst 993 21 980 994 996
subst 979 981 34 992 997
= 0 978
+ 615 0
+ 123 28
= 1000 1001
+ 121 8
+ 1003 0
+ 121 11
= 1004 1005
all 1006
spec 26 20 119
spec 1007 8 1008
spec 1002 0 1009
subst 999 22 23 1010 996
subst 977 22 34 998 1011
gen 1012
gen 1013
gen 1014
mp 38 975 1015
intro 1016
+ 20 16
+ 124 20
= 0 1019
spec 1007 0 1008
spec 988 8 1021
refl 29
law 1023
subst 1020 29 1018 1022 1024
= 976 135
= 28 391
spec 18 8 119
spec 1027 0 1028
refl 23
law 1030
subst 1026 11 16 1029 1031
subst 977 1018 29 1025 1032
subst 979 23 29 1033 1010
gen 1034
gen 1035
gen 1036
mp 33 1017 1037
intro 1038
+ 21 103
+ 20 662
= 1040 1041
imp 24 1042
all 1043
+ 11 1
+ 8 2
= 1045 1046
ind 24
+ 21 1
= 1049 0
= 21 28
= 0 145
refl 2
law 1053
subst 1052 2 0 689 1054
subst 1051 0 2 1055 198
add0 11
law 1057
subst 1050 11 1046 1056 1058
mp 1047 1048 1059
+ 615 9
= 1061 0
s 22
s 978
= 1064 0
s 23
s 976
= 1067 0
+ 20 12
+ 123 699
= 1070 135
= 0 695
refl 662
law 1073
subst 1072 662 12 749 1074
refl 1069
law 1076
subst 1071 12 662 1075 1077
= 0 1070
addS 20 11
law 1080
subst 1079 1069 1066 1081 1077
subst 1068 1069 1041 1078 1082
= 1064 103
refl 1063
law 1085
subst 1084 22 23 119 1086
subst 1065 1066 1041 1083 1087
addS 21 0
law 1089
subst 1062 1063 1041 1088 1090
intro 1091
gen 1092
mp 1044 1060 1093
gen 1094
gen 1095
mp 27 1039 1096
intro 1097
+ 103 8
= 662 1099
imp 17 1100
all 1101
= 2 5
ind 17
= 145 0
+ 1 8
= 0 1106
refl 5
law 1108
subst 1107 5 0 516 1109
subst 1105 0 5 1110 689
mp 1103 1104 1111
= 695 0
= 699 0
s 16
+ 9 20
= 0 1116
spec 14 0 119
spec 13 8 1118
refl 1099
law 1120
subst 1117 1099 1115 1119 1121
= 699 103
refl 12
law 1124
subst 1123 11 16 119 1125
subst 1114 1115 1099 1122 1126
subst 1113 12 1099 1127 749
intro 1128
gen 1129
mp 1102 1112 1130
gen 1131
mp 19 1098 1132
intro 1133
+ 9 103
s 662
= 1135 1136
imp 13 1137
all 1138
+ 103 1
s 2
= 1140 1141
ind 13
+ 9 1
= 1144 0
subst 344 0 2 1055 369
add0 103
law 1147
subst 1145 103 1141 1146 1148
mp 1142 1143 1149
+ 92 9
= 1151 0
s 10
+ 92 8
s 1154
= 1155 0
s 12
s 699
= 1158 103
refl 1157
law 1160
subst 1159 12 662 1075 1161
= 1155 103
refl 1153
law 1164
subst 1163 10 12 119 1165
subst 1156 1157 1136 1162 1166
addS 9 0
law 1168
subst 1152 1153 1136 1167 1169
intro 1170
gen 1171
mp 1139 1150 1172
gen 1173
mp 15 1134 1174
intro 1175
+ 1 103
= 1177 103
imp 6 1178
all 1179
+ 1 1
= 1181 1
ind 6
add0 1
law 1184
mp 1182 1183 1185
+ 1 9
= 1187 0
s 5
s 1106
= 1190 103
refl 1189
law 1192
subst 1191 5 0 119 1193
addS 1 0
law 1195
subst 1188 1189 103 1194 1196
intro 1197
gen 1198
mp 1180 1186 1199
mp 7 1176 1200
intro 1201
gen 689
mp 4 1202 1203"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((((n2 * n3) = 0) → (((n0 + n3) = (n1 + n2)) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((n2 * n3) = 0) ∧ ((n0 + n3) = (n1 + n2))))))) :=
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
