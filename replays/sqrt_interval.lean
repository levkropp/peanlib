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
v n0
+ 0 1
v n1
+ 3 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
* 3 3
+ 10 1
+ 10 0
= 11 12
imp 13 6
all 14
imp 15 6
s 12
+ 17 1
s 3
* 19 19
= 18 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 16 25
imp 26 6
imp 9 27
all 28
all 29"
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
= 8 5
bot
imp 70 71
all 72
imp 73 71
all 74
= 5 1
= 25 5
imp 77 71
all 78
imp 79 71
imp 76 80
all 81
all 82
v n3
+ 84 1
= 85 17
imp 86 71
all 87
imp 88 71
= 85 5
imp 90 71
all 91
imp 92 71
imp 80 93
imp 89 94
all 95
all 96
all 97
v n4
+ 99 1
= 100 84
imp 101 71
all 102
imp 103 71
+ 99 17
+ 105 1
+ 84 5
= 106 107
imp 108 71
all 109
imp 110 71
imp 80 111
imp 104 112
all 113
all 114
all 115
all 116
s 17
+ 118 1
= 119 6
imp 120 71
all 121
imp 122 71
imp 80 123
all 124
all 125
* 5 5
+ 127 17
s 128
+ 129 1
* 6 6
= 130 131
imp 132 71
all 133
imp 134 71
+ 127 1
= 136 128
imp 137 71
all 138
imp 139 71
hyp
* 1 1
+ 142 5
= 143 143
spec 138 5 141
refl 143
law 146
mp 144 145 147
intro 148
mp 140 141 149
= 130 129
imp 151 71
all 152
imp 153 71
* 17 17
+ 155 84
s 156
+ 157 1
= 158 157
imp 159 71
all 160
imp 161 71
= 158 5
imp 163 71
all 164
imp 165 71
imp 166 166
imp 162 167
s 1
* 169 169
* 84 84
+ 171 99
s 172
+ 173 1
= 174 17
imp 175 71
all 176
imp 177 71
= 174 5
imp 179 71
all 180
imp 181 71
imp 80 182
imp 178 183
all 184
s 143
spec 97 186 141
spec 185 186 187
spec 168 170 188
= 186 186
= 129 1
imp 191 166
spec 82 186 141
spec 192 186 193
refl 186
law 195
mp 190 194 196
mp 154 189 197
+ 5 5
+ 127 199
s 200
+ 201 1
= 202 131
imp 203 71
all 204
imp 205 71
= 130 201
imp 207 71
all 208
imp 209 71
+ 17 17
+ 155 211
s 212
= 158 213
imp 214 71
all 215
imp 216 71
+ 213 1
= 218 5
imp 219 71
all 220
imp 221 71
imp 222 166
imp 217 223
+ 1 1
+ 142 225
s 226
spec 185 227 187
spec 224 170 228
+ 128 1
= 230 200
imp 231 71
all 232
imp 233 71
+ 156 1
= 235 5
imp 236 71
all 237
imp 238 71
= 158 6
imp 240 71
all 241
imp 242 71
imp 239 243
spec 125 143 141
spec 244 226 245
= 25 199
imp 247 71
all 248
imp 249 71
= 136 127
imp 251 71
all 252
imp 253 71
+ 155 1
= 255 155
imp 256 71
all 257
imp 258 71
+ 155 5
= 235 260
imp 261 71
all 262
imp 263 71
imp 93 264
imp 259 265
+ 171 1
= 267 171
imp 268 71
all 269
imp 270 71
+ 171 17
+ 272 1
+ 171 5
= 273 274
imp 275 71
all 276
imp 277 71
imp 80 278
imp 271 279
all 280
* 99 99
+ 282 1
= 283 84
imp 284 71
all 285
imp 286 71
+ 282 17
+ 288 1
= 289 107
imp 290 71
all 291
imp 292 71
imp 80 293
imp 287 294
all 295
all 296
spec 116 142 141
spec 297 142 298
spec 281 5 299
spec 266 225 300
spec 74 142 141
mp 254 301 302
mp 250 303 141
mp 234 246 304
mp 210 229 305
= 227 170
= 201 1
imp 308 222
spec 82 227 141
spec 309 170 310
+ 1 142
+ 1 312
+ 39 313
= 1 131
= 131 1
+ 39 1
* 317 317
+ 39 5
* 319 319
= 320 1
+ 317 312
+ 319 1
+ 39 8
= 323 324
all 325
spec 23 39 141
spec 326 1 327
spec 325 312 328
* 39 317
* 1 317
+ 330 331
* 39 319
* 5 319
+ 333 334
= 335 1
+ 317 331
+ 319 334
= 338 323
= 334 1
+ 40 142
* 5 39
+ 342 127
+ 1 127
= 343 344
spec 41 1 141
refl 341
law 347
subst 345 40 1 346 348
* 5 317
+ 342 47
= 350 351
spec 62 1 141
spec 61 39 353
spec 352 1 354
subst 340 341 312 349 355
refl 337
law 357
subst 339 331 312 356 358
+ 1 334
= 335 360
= 333 1
* 39 39
+ 363 43
* 39 5
+ 363 365
= 366 1
+ 39 43
+ 39 365
= 369 317
spec 44 1 141
refl 368
law 372
subst 370 43 1 371 373
+ 1 365
= 366 375
spec 44 39 141
refl 364
law 378
subst 376 363 39 377 379
subst 367 368 317 374 380
= 330 364
* 39 8
+ 365 43
= 383 384
all 385
spec 62 39 141
spec 386 39 387
spec 382 1 388
subst 362 364 317 381 389
refl 332
law 391
subst 361 330 317 390 392
subst 336 337 322 359 393
* 319 1
+ 43 47
= 395 396
all 397
spec 68 39 141
spec 398 1 399
spec 397 317 400
subst 321 332 322 394 401
subst 321 322 314 329 402
* 317 169
* 319 6
= 405 395
= 6 1
+ 1 39
spec 15 1 141
spec 14 39 409
+ 5 39
= 1 411
= 411 1
+ 1 0
s 414
+ 5 0
s 416
= 417 169
add0 1
law 419
refl 415
law 421
subst 418 414 1 420 422
addS 1 0
law 424
subst 413 415 169 423 425
refl 408
law 427
subst 412 408 169 426 428
subst 407 408 317 410 429
refl 404
law 431
subst 406 169 317 430 432
* 1 6
= 131 434
refl 170
law 436
subst 435 169 317 430 437
subst 316 404 318 433 438
subst 316 318 314 403 439
subst 315 170 314 440 437
+ 313 39
+ 5 127
+ 5 443
+ 444 39
= 445 1
+ 39 312
+ 1 447
+ 5 317
= 449 324
spec 34 1 141
spec 33 39 451
spec 450 312 452
+ 312 39
+ 1 454
+ 443 39
+ 5 456
= 457 8
= 456 1
+ 39 142
+ 1 460
spec 450 142 452
+ 142 39
+ 1 463
+ 127 39
+ 5 465
= 466 8
= 136 344
spec 15 142 141
spec 468 39 469
refl 464
law 471
subst 467 463 460 470 472
+ 443 1
+ 5 136
= 474 475
spec 23 1 141
spec 22 142 477
spec 476 39 478
subst 459 464 461 473 479
subst 459 461 447 462 480
refl 455
law 482
subst 458 454 447 481 483
+ 444 1
+ 5 474
= 485 486
spec 22 312 477
spec 487 39 488
subst 446 455 448 484 489
subst 446 448 314 453 490
s 313
= 1 445
+ 313 0
s 494
+ 444 0
s 496
= 497 169
add0 313
law 499
refl 495
law 501
subst 498 494 313 500 502
addS 313 0
law 504
subst 446 495 492 503 505
refl 442
law 507
subst 493 442 492 506 508
= 201 169
= 200 1
+ 142 1
+ 1 512
+ 127 5
+ 5 514
= 515 8
spec 468 1 469
refl 513
law 518
subst 516 512 312 517 519
+ 127 8
= 521 475
+ 155 8
+ 5 255
= 523 524
all 525
spec 34 142 141
spec 526 1 527
spec 522 1 528
subst 511 513 313 520 529
refl 227
law 531
subst 510 226 313 530 532
subst 308 492 442 509 533
subst 308 442 314 491 534
subst 308 314 170 441 535
mp 307 311 536
mp 206 306 537
mp 135 198 538
mp 135 150 539
intro 540
intro 541
gen 542
gen 543
intro 544
s 84
+ 546 1
= 547 118
imp 548 71
all 549
imp 550 71
spec 549 1 141
+ 546 5
= 553 169
= 1 17
= 1 107
refl 25
law 557
subst 556 25 5 141 558
refl 5
law 560
subst 555 5 25 559 561
= 553 1
+ 1 17
+ 39 564
s 25
s 107
= 1 567
= 567 1
+ 564 39
+ 5 84
+ 571 39
= 572 1
+ 39 17
+ 1 574
spec 450 17 452
+ 17 39
+ 1 577
+ 84 39
+ 5 579
= 580 8
+ 1 84
= 85 582
spec 15 17 141
spec 583 39 584
refl 578
law 586
subst 581 577 574 585 587
+ 571 1
+ 5 85
= 589 590
spec 22 17 477
spec 591 39 592
subst 573 578 575 588 593
subst 573 575 565 576 594
s 564
= 1 572
+ 564 0
s 598
+ 571 0
s 600
= 601 169
add0 564
law 603
refl 599
law 605
subst 602 598 564 604 606
addS 564 0
law 608
subst 573 599 596 607 609
refl 570
law 611
subst 597 570 596 610 612
= 567 169
spec 583 1 584
refl 566
law 616
subst 614 25 564 615 617
subst 569 596 570 613 618
subst 569 570 565 595 619
subst 568 566 565 620 617
+ 574 1
+ 39 84
+ 623 5
= 624 1
+ 39 25
+ 39 107
= 627 317
refl 626
law 629
subst 628 25 564 615 630
+ 623 1
+ 39 85
= 632 633
spec 326 17 327
spec 634 1 635
subst 625 626 565 631 636
= 553 13
= 546 1
= 1 579
= 579 1
+ 17 0
s 642
+ 84 0
s 644
= 645 169
add0 17
law 647
refl 643
law 649
subst 646 642 17 648 650
addS 17 0
law 652
subst 641 643 118 651 653
refl 577
law 655
subst 640 577 118 654 656
subst 639 577 574 585 657
refl 119
law 659
subst 638 118 574 658 660
subst 563 622 565 637 661
subst 563 565 566 621 662
subst 554 25 5 562 663
mp 120 552 664
intro 665
mp 551 141 666
intro 667
gen 668
mp 79 141 669
intro 670
dne 671
intro 672
gen 673
gen 674
mp 126 545 675
intro 676
v n5
+ 678 84
+ 679 1
= 680 105
imp 681 71
all 682
imp 683 71
v n6
+ 685 99
+ 686 1
= 687 679
imp 688 71
all 689
imp 690 71
+ 679 8
= 692 105
spec 689 8 141
+ 686 18
= 695 582
+ 678 5
= 1 678
+ 685 17
= 1 699
refl 697
law 701
subst 700 697 99 141 702
refl 99
law 704
subst 698 99 697 703 705
+ 699 1
= 695 707
= 1 84
+ 99 5
= 1 710
refl 85
law 712
subst 711 85 17 141 713
refl 17
law 715
subst 709 17 85 714 716
= 695 1
+ 84 678
+ 5 719
+ 1 720
+ 697 85
+ 699 710
= 1 723
= 723 1
+ 5 678
+ 726 582
+ 17 685
+ 5 99
+ 728 729
= 730 1
+ 1 719
+ 5 732
+ 84 8
= 734 590
all 735
spec 34 5 141
spec 736 1 737
spec 32 719 738
+ 678 582
+ 5 740
+ 685 729
+ 17 742
= 743 25
= 742 1
+ 1 679
+ 5 686
= 747 8
+ 685 1
+ 1 685
= 749 750
spec 15 678 141
spec 751 84 752
refl 746
law 754
subst 748 679 719 753 755
+ 685 8
+ 5 749
= 757 758
v n7
+ 760 8
+ 760 1
+ 5 762
= 761 763
all 764
spec 34 678 141
spec 765 1 766
spec 759 84 767
subst 745 746 732 756 768
refl 741
law 770
subst 744 740 732 769 771
+ 728 1
+ 17 749
= 773 774
+ 107 1
= 776 734
all 777
spec 23 5 141
spec 778 678 779
spec 775 582 780
subst 731 741 733 772 781
subst 731 733 721 739 782
+ 726 85
+ 728 710
= 785 773
+ 1 99
= 100 787
spec 15 84 141
spec 788 1 789
refl 784
law 791
subst 786 85 582 790 792
+ 1 710
= 723 794
spec 751 5 752
refl 722
law 797
subst 795 697 726 796 798
subst 725 784 727 793 799
subst 725 727 721 783 800
subst 724 722 721 801 798
+ 719 13
+ 99 685
+ 5 17
+ 804 805
= 806 1
+ 1 726
+ 84 808
+ 5 728
+ 99 810
= 811 1
+ 84 726
+ 1 813
+ 99 728
+ 5 815
= 816 8
+ 99 25
+ 17 100
= 818 819
+ 678 8
+ 678 1
+ 5 822
= 821 823
all 824
spec 34 84 141
spec 825 5 826
spec 820 678 827
refl 814
law 829
subst 817 813 720 828 830
+ 99 8
+ 5 100
= 832 833
spec 825 1 826
spec 834 726 835
subst 812 814 721 831 836
+ 678 13
+ 84 838
+ 685 805
+ 99 840
= 841 100
= 840 1
+ 1 697
+ 5 699
= 845 8
refl 844
law 847
subst 846 697 726 796 848
spec 759 5 767
subst 843 844 808 849 850
refl 839
law 852
subst 842 838 808 851 853
+ 804 1
+ 99 749
= 855 856
+ 697 1
= 858 821
all 859
spec 23 84 141
spec 860 678 861
spec 857 13 862
subst 807 839 809 854 863
subst 807 809 721 837 864
+ 719 8
+ 804 18
= 867 855
= 25 564
spec 15 5 141
spec 869 1 870
refl 866
law 872
subst 868 8 13 871 873
+ 1 18
= 695 875
refl 692
law 877
subst 876 679 719 753 878
subst 718 866 803 874 879
subst 718 803 721 865 880
subst 718 721 722 802 881
subst 708 85 17 717 882
subst 696 697 99 706 883
mp 693 694 884
intro 885
mp 691 141 886
intro 887
gen 888
mp 88 141 889
intro 890
dne 891
mp 684 141 892
intro 893
gen 894
mp 103 141 895
intro 896
dne 897
intro 898
intro 899
gen 900
gen 901
gen 902
gen 903
mp 117 677 904
intro 905
= 100 17
imp 907 71
all 908
imp 909 71
= 822 84
imp 911 71
all 912
imp 913 71
= 832 17
spec 912 8 141
+ 678 18
= 917 1
= 917 13
= 1 99
+ 678 17
= 1 921
refl 710
law 923
subst 922 710 84 141 924
refl 84
law 926
subst 920 84 710 925 927
+ 1 729
+ 710 1
+ 921 5
= 1 931
= 931 1
+ 729 1
+ 17 678
+ 935 5
= 936 1
+ 5 787
spec 32 99 738
+ 17 697
= 940 25
+ 1 678
= 822 942
spec 15 99 141
spec 943 1 944
refl 833
law 946
subst 941 100 787 945 947
+ 935 1
+ 17 822
= 949 950
spec 778 99 779
spec 951 1 952
subst 937 833 938 948 953
subst 937 938 929 939 954
= 931 13
spec 943 5 944
refl 930
law 958
subst 956 710 729 957 959
subst 933 934 929 955 960
subst 932 930 929 961 959
+ 99 13
+ 678 805
= 964 1
+ 5 921
= 966 8
refl 794
law 968
subst 967 710 729 957 969
all 759
spec 34 99 141
spec 971 1 972
spec 824 5 973
subst 965 794 929 970 974
= 917 822
refl 832
law 977
subst 976 8 13 871 978
subst 918 963 929 975 979
subst 918 929 930 962 980
subst 919 710 84 928 981
subst 918 85 17 717 982
mp 915 916 983
intro 984
mp 914 141 985
intro 986
gen 987
mp 88 141 988
intro 989
dne 990
mp 910 141 991
intro 992
gen 993
mp 88 141 994
intro 995
dne 996
intro 997
intro 998
gen 999
gen 1000
gen 1001
mp 98 906 1002
intro 1003
= 416 1
spec 78 0 141
= 642 1
add0 5
law 1008
subst 1007 5 1 141 1009
mp 1005 1006 1010
intro 1011
intro 1012
gen 1013
gen 1014
mp 83 1004 1015
intro 1016
= 414 1
spec 72 0 141
mp 1018 1019 420
intro 1020
gen 1021
mp 75 1017 1022
intro 1023
+ 84 17
* 1025 5
= 1026 1
* 1 18
* 5 1025
= 1029 1
* 1 17
+ 1031 52
* 5 84
* 5 17
+ 1033 1034
= 1035 1
+ 58 52
* 84 5
+ 1038 1034
+ 1038 1
= 1039 1040
spec 54 1 141
spec 53 5 1042
refl 1037
law 1044
subst 1041 52 47 1043 1045
+ 1 1034
= 1035 1047
spec 53 17 1042
refl 1032
law 1050
subst 1048 1031 58 1049 1051
subst 1036 1037 65 1046 1052
* 5 85
+ 1033 47
= 1054 1055
spec 61 17 353
spec 1056 5 1057
subst 1030 1032 65 1053 1058
* 1025 1
* 1 1025
= 1060 1061
spec 54 18 141
spec 1062 1 1063
subst 1027 1028 65 1059 1064
gen 1065
gen 1066
gen 1067
mp 69 1024 1068
intro 1069
+ 5 169
* 17 1071
* 17 169
+ 57 1073
= 1072 1074
imp 60 1075
all 1076
* 5 414
* 5 0
+ 47 1079
= 1078 1080
ind 60
* 17 416
= 1083 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 1087 1088
* 17 0
= 1 1090
mul0 5
law 1092
refl 1079
law 1094
subst 1091 1079 0 1093 1095
refl 1086
law 1097
subst 1089 0 1079 1096 1098
= 1 1087
add0 47
law 1101
subst 1100 1086 47 1102 1098
subst 1085 1086 1080 1099 1103
= 1083 58
refl 1078
law 1106
subst 1105 414 1 420 1107
subst 1084 47 1080 1104 1108
mp 1081 1082 1109
+ 17 6
* 84 1111
= 1112 1
* 17 9
s 18
* 84 1115
= 1116 1
+ 56 17
* 84 18
+ 1119 84
= 1120 1
+ 59 17
* 84 17
+ 1123 1038
+ 1124 84
= 1125 1
+ 58 17
+ 57 1127
+ 1038 84
+ 1123 1129
+ 1123 1
= 1130 1131
* 84 6
= 1 1133
mulS 17 1
law 1135
refl 1073
law 1137
subst 1134 1073 1127 1136 1138
refl 1128
law 1140
subst 1132 1127 1073 1139 1141
+ 1124 1
+ 1123 1040
= 1143 1144
* 99 84
+ 1146 5
+ 1147 1
+ 1146 8
= 1148 1149
all 1150
spec 23 57 141
spec 1151 58 1152
spec 1145 17 1153
subst 1126 1128 1074 1142 1154
= 1120 582
refl 1118
law 1157
subst 1156 56 59 141 1158
subst 1121 1122 1074 1155 1159
mulS 17 8
law 1161
subst 1117 1118 1074 1160 1162
* 84 1
= 1112 1164
addS 5 1
law 1166
refl 1072
law 1168
subst 1165 1071 9 1167 1169
subst 1113 1114 1074 1163 1170
intro 1171
gen 1172
mp 1077 1110 1173
gen 1174
gen 1175
mp 63 1070 1176
intro 1177
* 5 169
* 169 5
= 1179 1180
imp 53 1181
all 1182
* 1 0
= 1184 36
ind 53
= 1079 1
* 0 5
= 1 1188
spec 37 1 141
refl 36
law 1191
subst 1189 36 0 1190 1192
mul0 1
law 1194
subst 1187 0 36 1193 1195
mp 1185 1186 1196
* 17 6
= 1198 1
+ 47 5
+ 57 17
= 1201 1
+ 52 5
* 6 17
= 1 1204
spec 50 1 141
spec 49 5 1206
refl 1180
law 1208
subst 1205 1180 1203 1207 1209
= 1201 564
refl 1200
law 1212
subst 1211 47 52 141 1213
subst 1202 1203 1180 1210 1214
mulS 5 1
law 1216
subst 1199 1200 1180 1215 1217
intro 1218
gen 1219
mp 1183 1197 1220
gen 1221
mp 55 1178 1222
intro 1223
* 6 169
+ 1179 169
= 1225 1226
imp 49 1227
all 1228
* 169 0
+ 1184 0
= 1230 1231
ind 49
* 6 0
= 1234 1
= 0 1
+ 1079 0
= 1 1237
add0 1184
law 1239
refl 1231
law 1241
subst 1238 1231 1184 1240 1242
= 1 1079
refl 1184
law 1245
subst 1244 1184 0 1195 1246
subst 1236 1184 1231 1243 1247
mul0 169
law 1249
subst 1235 0 1231 1248 1250
mp 1232 1233 1251
* 118 6
= 1253 1
+ 46 6
* 118 5
+ 1256 118
= 1257 1
+ 48 6
+ 57 5
+ 1260 118
= 1261 1
+ 48 5
s 1263
+ 1260 17
s 1265
= 1266 1
+ 1200 1
s 1268
+ 1201 5
s 1270
= 1271 1
+ 1200 169
+ 1201 6
+ 1 6
= 1274 1275
= 1 1198
refl 1179
law 1278
subst 1277 1179 1200 1217 1279
refl 1273
law 1281
subst 1276 1200 1179 1280 1282
= 1 1274
addS 1200 1
law 1285
subst 1284 1273 1269 1286 1282
subst 1272 1273 1226 1283 1287
= 1266 169
+ 1260 1
+ 1088 5
= 1290 1291
+ 1123 5
+ 1293 1
+ 1131 5
= 1294 1295
all 1296
spec 29 47 141
spec 1297 1 1298
spec 1292 5 1299
refl 1264
law 1301
subst 1289 1263 1268 1300 1302
subst 1267 1269 1226 1288 1303
addS 48 5
law 1305
subst 1262 1264 1226 1304 1306
+ 1 118
= 1257 1308
refl 1255
law 1310
subst 1309 46 48 141 1311
subst 1258 1259 1226 1307 1312
mulS 6 1
law 1314
subst 1254 1255 1226 1313 1315
intro 1316
gen 1317
mp 1229 1252 1318
gen 1319
mp 51 1224 1320
intro 1321
* 39 169
= 1323 169
imp 44 1324
all 1325
* 39 0
= 1327 0
ind 44
mul0 39
law 1330
mp 1328 1329 1331
* 39 6
= 1333 1
+ 43 39
+ 365 39
= 1336 1
+ 43 0
s 1338
+ 365 0
s 1340
= 1341 1
s 43
s 365
= 1344 169
refl 1343
law 1346
subst 1345 43 1 141 1347
= 1341 169
add0 43
law 1350
refl 1339
law 1352
subst 1349 1338 43 1351 1353
subst 1342 1343 169 1348 1354
addS 43 0
law 1356
subst 1337 1339 169 1355 1357
mulS 39 1
law 1359
subst 1334 1335 169 1358 1360
intro 1361
gen 1362
mp 1326 1332 1363
mp 45 1322 1364
intro 1365
= 342 1
+ 1184 1
+ 1079 5
= 1369 1
spec 3 1 141
= 1369 13
refl 1368
law 1373
subst 1372 1184 0 1195 1374
subst 1370 2 1 1371 1375
mulS 1 0
law 1377
subst 1367 1368 1 1376 1378
gen 1379
mp 42 1366 1380
intro 1381
* 0 169
= 1383 0
imp 37 1384
all 1385
* 0 0
= 1387 0
ind 37
mul0 0
law 1390
mp 1388 1389 1391
* 0 6
= 1393 1
+ 36 0
+ 1188 0
= 1396 1
add0 36
law 1398
subst 1397 36 0 141 1399
mulS 0 1
law 1401
subst 1394 1395 0 1400 1402
intro 1403
gen 1404
mp 1386 1392 1405
mp 38 1382 1406
intro 1407
+ 84 18
= 1409 1
+ 1025 5
= 1411 1
+ 805 1
+ 17 84
+ 1414 1
+ 17 85
= 1415 1416
spec 778 17 779
spec 1417 1 1418
= 1411 13
spec 583 5 584
refl 19
law 1422
subst 1420 18 805 1421 1423
subst 1412 1413 31 1419 1424
= 1 1411
+ 1025 1
+ 84 25
= 1427 1428
= 930 832
all 1430
spec 23 17 141
spec 1431 5 1432
spec 1429 1 1433
subst 1426 19 20 1434 1423
subst 1410 19 31 1425 1435
gen 1436
gen 1437
gen 1438
mp 35 1408 1439
intro 1440
+ 17 13
+ 107 17
= 1 1443
spec 1431 1 1432
spec 777 5 1445
refl 26
law 1447
subst 1444 26 1442 1446 1448
= 1409 85
refl 20
law 1451
subst 1450 8 13 871 1452
subst 1410 1442 26 1449 1453
subst 1412 20 26 1454 1434
gen 1455
gen 1456
gen 1457
mp 30 1441 1458
intro 1459
+ 18 169
+ 17 1071
= 1461 1462
imp 21 1463
all 1464
+ 8 0
+ 5 414
= 1466 1467
ind 21
+ 18 0
= 1470 1
= 18 25
= 1 416
refl 414
law 1474
subst 1473 414 1 420 1475
refl 8
law 1477
subst 1472 1 414 1476 1478
add0 8
law 1480
subst 1471 8 1467 1479 1481
mp 1468 1469 1482
+ 1025 6
= 1484 1
s 19
s 1411
= 1487 1
s 20
s 1409
= 1490 1
+ 17 9
+ 84 1115
= 1493 85
= 1 1111
refl 1071
law 1496
subst 1495 1071 9 1167 1497
refl 1492
law 1499
subst 1494 9 1071 1498 1500
= 1 1493
addS 17 8
law 1503
subst 1502 1492 1489 1504 1500
subst 1491 1492 1462 1501 1505
= 1487 169
refl 1486
law 1508
subst 1507 19 20 141 1509
subst 1488 1489 1462 1506 1510
addS 18 1
law 1512
subst 1485 1486 1462 1511 1513
intro 1514
gen 1515
mp 1465 1483 1516
gen 1517
gen 1518
mp 24 1460 1519
intro 1520
+ 169 5
= 1071 1522
imp 14 1523
all 1524
= 414 2
ind 14
+ 0 5
= 1 1528
refl 2
law 1530
subst 1529 2 1 1371 1531
subst 1005 1 2 1532 420
mp 1526 1527 1533
= 1111 1
= 1115 1
s 13
+ 6 17
= 1 1538
spec 11 1 141
spec 10 5 1540
refl 1522
law 1542
subst 1539 1522 1537 1541 1543
= 1115 169
refl 9
law 1546
subst 1545 8 13 141 1547
subst 1536 1537 1522 1544 1548
subst 1535 9 1522 1549 1167
intro 1550
gen 1551
mp 1525 1534 1552
gen 1553
mp 16 1521 1554
intro 1555
+ 6 169
s 1071
= 1557 1558
imp 10 1559
all 1560
+ 169 0
= 1562 415
ind 10
+ 6 0
= 1565 1
= 6 169
refl 169
law 1568
subst 1567 1 414 1476 1569
add0 169
law 1571
subst 1566 169 415 1570 1572
mp 1563 1564 1573
+ 118 6
= 1575 1
s 7
+ 118 5
s 1578
= 1579 1
s 9
s 1115
= 1582 169
refl 1581
law 1584
subst 1583 9 1071 1498 1585
= 1579 169
refl 1577
law 1588
subst 1587 7 9 141 1589
subst 1580 1581 1558 1586 1590
addS 6 1
law 1592
subst 1576 1577 1558 1591 1593
intro 1594
gen 1595
mp 1561 1574 1596
gen 1597
mp 12 1556 1598
intro 1599
+ 0 169
= 1601 169
imp 3 1602
all 1603
+ 0 0
= 1605 0
ind 3
add0 0
law 1608
mp 1606 1607 1609
+ 0 6
= 1611 1
s 2
s 1528
= 1614 169
refl 1613
law 1616
subst 1615 2 1 141 1617
addS 0 1
law 1619
subst 1612 1613 169 1618 1620
intro 1621
gen 1622
mp 1604 1610 1623
mp 4 1600 1624"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (n1 + n1)) → False)) → False) → ((((∀ n2 : Nat, ((((n1 * n1) + n2) = ((n1 * n1) + n0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((n1 * n1) + n0)) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (n1 + n1))) → ((∃ n2 : Nat, (((n1 * n1) + n2) = ((n1 * n1) + n0))) ∧ (∃ n2 : Nat, (((Nat.succ ((n1 * n1) + n0)) + n2) = ((Nat.succ n1) * (Nat.succ n1)))))))) :=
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
