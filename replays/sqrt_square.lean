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
* 0 0
v n0
+ 1 2
= 3 1
bot
imp 4 5
all 6
imp 7 5
s 1
+ 9 2
s 0
* 11 11
= 10 12
imp 13 5
all 14
imp 15 5
imp 16 5
imp 8 17
imp 18 5
all 19"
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
* 5 5
s 76
+ 77 1
* 6 6
= 78 79
imp 80 71
all 81
imp 82 71
all 83
+ 76 1
= 85 76
imp 86 71
all 87
imp 88 71
hyp
* 1 1
spec 74 91 90
mp 89 90 92
spec 83 1 90
mp 83 93 94
intro 95
gen 96
intro 97
s 91
+ 1 1
+ 99 100
s 1
* 102 102
= 101 103
spec 81 100 90
+ 5 5
+ 77 106
= 107 1
+ 1 91
+ 1 109
+ 39 110
= 1 79
= 79 1
+ 39 1
* 114 114
+ 39 5
* 116 116
= 117 1
+ 114 109
+ 116 1
+ 39 8
= 120 121
all 122
spec 23 39 90
spec 123 1 124
spec 122 109 125
* 39 114
* 1 114
+ 127 128
* 39 116
* 5 116
+ 130 131
= 132 1
+ 114 128
+ 116 131
= 135 120
= 131 1
+ 40 91
* 5 39
+ 139 76
+ 1 76
= 140 141
spec 41 1 90
refl 138
law 144
subst 142 40 1 143 145
* 5 114
+ 139 47
= 147 148
spec 62 1 90
spec 61 39 150
spec 149 1 151
subst 137 138 109 146 152
refl 134
law 154
subst 136 128 109 153 155
+ 1 131
= 132 157
= 130 1
* 39 39
+ 160 43
* 39 5
+ 160 162
= 163 1
+ 39 43
+ 39 162
= 166 114
spec 44 1 90
refl 165
law 169
subst 167 43 1 168 170
+ 1 162
= 163 172
spec 44 39 90
refl 161
law 175
subst 173 160 39 174 176
subst 164 165 114 171 177
= 127 161
* 39 8
+ 162 43
= 180 181
all 182
spec 62 39 90
spec 183 39 184
spec 179 1 185
subst 159 161 114 178 186
refl 129
law 188
subst 158 127 114 187 189
subst 133 134 119 156 190
* 116 1
+ 43 47
= 192 193
all 194
spec 68 39 90
spec 195 1 196
spec 194 114 197
subst 118 129 119 191 198
subst 118 119 111 126 199
* 114 102
* 116 6
= 202 192
= 6 1
+ 1 39
spec 15 1 90
spec 14 39 206
+ 5 39
= 1 208
= 208 1
+ 1 0
s 211
+ 5 0
s 213
= 214 102
add0 1
law 216
refl 212
law 218
subst 215 211 1 217 219
addS 1 0
law 221
subst 210 212 102 220 222
refl 205
law 224
subst 209 205 102 223 225
subst 204 205 114 207 226
refl 201
law 228
subst 203 102 114 227 229
* 1 6
= 79 231
refl 103
law 233
subst 232 102 114 227 234
subst 113 201 115 230 235
subst 113 115 111 200 236
subst 112 103 111 237 234
+ 39 91
+ 239 100
+ 39 76
+ 241 106
= 242 1
+ 91 100
+ 39 244
+ 76 106
+ 39 246
= 247 114
= 246 1
+ 91 1
+ 1 250
+ 76 5
+ 5 252
= 253 8
= 85 141
spec 15 91 90
spec 255 1 256
refl 251
law 258
subst 254 250 109 257 259
+ 76 8
+ 5 85
= 261 262
* 17 17
+ 264 8
+ 264 1
+ 5 266
= 265 267
all 268
spec 34 91 90
spec 269 1 270
spec 263 1 271
subst 249 251 110 260 272
refl 245
law 274
subst 248 244 110 273 275
+ 241 1
+ 39 85
= 277 278
spec 123 91 124
spec 279 100 280
subst 243 245 111 276 281
+ 1 106
= 107 283
= 77 1
+ 91 39
spec 255 39 256
+ 76 39
= 1 288
= 288 1
+ 91 0
s 291
+ 76 0
s 293
= 294 102
add0 91
law 296
refl 292
law 298
subst 295 291 91 297 299
addS 91 0
law 301
subst 290 292 99 300 302
refl 286
law 304
subst 289 286 99 303 305
subst 285 286 239 287 306
refl 101
law 308
subst 284 99 239 307 309
subst 108 240 111 282 310
subst 108 111 103 238 311
mp 104 105 312
intro 313
gen 314
mp 84 98 315
intro 316
= 211 1
spec 72 0 90
mp 318 319 217
intro 320
gen 321
mp 75 317 322
intro 323
v n3
+ 325 17
* 326 5
= 327 1
* 1 18
* 5 326
= 330 1
* 1 17
+ 332 52
* 5 325
* 5 17
+ 334 335
= 336 1
+ 58 52
* 325 5
+ 339 335
+ 339 1
= 340 341
spec 54 1 90
spec 53 5 343
refl 338
law 345
subst 342 52 47 344 346
+ 1 335
= 336 348
spec 53 17 343
refl 333
law 351
subst 349 332 58 350 352
subst 337 338 65 347 353
+ 325 1
* 5 355
+ 334 47
= 356 357
spec 61 17 150
spec 358 5 359
subst 331 333 65 354 360
* 326 1
* 1 326
= 362 363
spec 54 18 90
spec 364 1 365
subst 328 329 65 361 366
gen 367
gen 368
gen 369
mp 69 324 370
intro 371
+ 5 102
* 17 373
* 17 102
+ 57 375
= 374 376
imp 60 377
all 378
* 5 211
* 5 0
+ 47 381
= 380 382
ind 60
* 17 213
= 385 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 389 390
* 17 0
= 1 392
mul0 5
law 394
refl 381
law 396
subst 393 381 0 395 397
refl 388
law 399
subst 391 0 381 398 400
= 1 389
add0 47
law 403
subst 402 388 47 404 400
subst 387 388 382 401 405
= 385 58
refl 380
law 408
subst 407 211 1 217 409
subst 386 47 382 406 410
mp 383 384 411
+ 17 6
* 325 413
= 414 1
* 17 9
s 18
* 325 417
= 418 1
+ 56 17
* 325 18
+ 421 325
= 422 1
+ 59 17
* 325 17
+ 425 339
+ 426 325
= 427 1
+ 58 17
+ 57 429
+ 339 325
+ 425 431
+ 425 1
= 432 433
* 325 6
= 1 435
mulS 17 1
law 437
refl 375
law 439
subst 436 375 429 438 440
refl 430
law 442
subst 434 429 375 441 443
+ 426 1
+ 425 341
= 445 446
v n4
* 448 325
+ 449 5
+ 450 1
+ 449 8
= 451 452
all 453
spec 23 57 90
spec 454 58 455
spec 447 17 456
subst 428 430 376 444 457
+ 1 325
= 422 459
refl 420
law 461
subst 460 56 59 90 462
subst 423 424 376 458 463
mulS 17 8
law 465
subst 419 420 376 464 466
* 325 1
= 414 468
addS 5 1
law 470
refl 374
law 472
subst 469 373 9 471 473
subst 415 416 376 467 474
intro 475
gen 476
mp 379 412 477
gen 478
gen 479
mp 63 372 480
intro 481
* 5 102
* 102 5
= 483 484
imp 53 485
all 486
* 1 0
= 488 36
ind 53
= 381 1
* 0 5
= 1 492
spec 37 1 90
refl 36
law 495
subst 493 36 0 494 496
mul0 1
law 498
subst 491 0 36 497 499
mp 489 490 500
* 17 6
= 502 1
+ 47 5
+ 57 17
= 505 1
+ 52 5
* 6 17
= 1 508
spec 50 1 90
spec 49 5 510
refl 484
law 512
subst 509 484 507 511 513
+ 1 17
= 505 515
refl 504
law 517
subst 516 47 52 90 518
subst 506 507 484 514 519
mulS 5 1
law 521
subst 503 504 484 520 522
intro 523
gen 524
mp 487 501 525
gen 526
mp 55 482 527
intro 528
* 6 102
+ 483 102
= 530 531
imp 49 532
all 533
* 102 0
+ 488 0
= 535 536
ind 49
* 6 0
= 539 1
= 0 1
+ 381 0
= 1 542
add0 488
law 544
refl 536
law 546
subst 543 536 488 545 547
= 1 381
refl 488
law 550
subst 549 488 0 499 551
subst 541 488 536 548 552
mul0 102
law 554
subst 540 0 536 553 555
mp 537 538 556
s 17
* 558 6
= 559 1
+ 46 6
* 558 5
+ 562 558
= 563 1
+ 48 6
+ 57 5
+ 566 558
= 567 1
+ 48 5
s 569
+ 566 17
s 571
= 572 1
+ 504 1
s 574
+ 505 5
s 576
= 577 1
+ 504 102
+ 505 6
+ 1 6
= 580 581
= 1 502
refl 483
law 584
subst 583 483 504 522 585
refl 579
law 587
subst 582 504 483 586 588
= 1 580
addS 504 1
law 591
subst 590 579 575 592 588
subst 578 579 531 589 593
= 572 102
+ 566 1
+ 390 5
= 596 597
+ 425 5
+ 599 1
+ 433 5
= 600 601
all 602
spec 29 47 90
spec 603 1 604
spec 598 5 605
refl 570
law 607
subst 595 569 574 606 608
subst 573 575 531 594 609
addS 48 5
law 611
subst 568 570 531 610 612
+ 1 558
= 563 614
refl 561
law 616
subst 615 46 48 90 617
subst 564 565 531 613 618
mulS 6 1
law 620
subst 560 561 531 619 621
intro 622
gen 623
mp 534 557 624
gen 625
mp 51 529 626
intro 627
* 39 102
= 629 102
imp 44 630
all 631
* 39 0
= 633 0
ind 44
mul0 39
law 636
mp 634 635 637
* 39 6
= 639 1
+ 43 39
+ 162 39
= 642 1
+ 43 0
s 644
+ 162 0
s 646
= 647 1
s 43
s 162
= 650 102
refl 649
law 652
subst 651 43 1 90 653
= 647 102
add0 43
law 656
refl 645
law 658
subst 655 644 43 657 659
subst 648 649 102 654 660
addS 43 0
law 662
subst 643 645 102 661 663
mulS 39 1
law 665
subst 640 641 102 664 666
intro 667
gen 668
mp 632 638 669
mp 45 628 670
intro 671
= 139 1
+ 488 1
+ 381 5
= 675 1
spec 3 1 90
= 675 13
refl 674
law 679
subst 678 488 0 499 680
subst 676 2 1 677 681
mulS 1 0
law 683
subst 673 674 1 682 684
gen 685
mp 42 672 686
intro 687
* 0 102
= 689 0
imp 37 690
all 691
* 0 0
= 693 0
ind 37
mul0 0
law 696
mp 694 695 697
* 0 6
= 699 1
+ 36 0
+ 492 0
= 702 1
add0 36
law 704
subst 703 36 0 90 705
mulS 0 1
law 707
subst 700 701 0 706 708
intro 709
gen 710
mp 692 698 711
mp 38 688 712
intro 713
+ 325 18
= 715 1
+ 326 5
= 717 1
+ 5 17
+ 719 1
+ 17 325
+ 721 1
+ 17 355
= 722 723
+ 325 5
+ 725 1
+ 325 8
= 726 727
all 728
spec 23 5 90
spec 729 17 730
spec 724 1 731
= 717 13
= 355 459
spec 15 17 90
spec 734 5 735
refl 19
law 737
subst 733 18 719 736 738
subst 718 720 31 732 739
= 1 717
+ 326 1
+ 325 25
= 742 743
+ 448 5
+ 745 1
+ 448 8
= 746 747
all 748
spec 23 17 90
spec 749 5 750
spec 744 1 751
subst 741 19 20 752 738
subst 716 19 31 740 753
gen 754
gen 755
gen 756
mp 35 714 757
intro 758
+ 17 13
+ 725 17
= 1 761
spec 749 1 750
spec 728 5 763
refl 26
law 765
subst 762 26 760 764 766
= 715 355
= 25 515
spec 15 5 90
spec 769 1 770
refl 20
law 772
subst 768 8 13 771 773
subst 716 760 26 767 774
subst 718 20 26 775 752
gen 776
gen 777
gen 778
mp 30 759 779
intro 780
+ 18 102
+ 17 373
= 782 783
imp 21 784
all 785
+ 8 0
+ 5 211
= 787 788
ind 21
+ 18 0
= 791 1
= 18 25
= 1 213
refl 211
law 795
subst 794 211 1 217 796
refl 8
law 798
subst 793 1 211 797 799
add0 8
law 801
subst 792 8 788 800 802
mp 789 790 803
+ 326 6
= 805 1
s 19
s 717
= 808 1
s 20
s 715
= 811 1
+ 17 9
+ 325 417
= 814 355
= 1 413
refl 373
law 817
subst 816 373 9 471 818
refl 813
law 820
subst 815 9 373 819 821
= 1 814
addS 17 8
law 824
subst 823 813 810 825 821
subst 812 813 783 822 826
= 808 102
refl 807
law 829
subst 828 19 20 90 830
subst 809 810 783 827 831
addS 18 1
law 833
subst 806 807 783 832 834
intro 835
gen 836
mp 786 804 837
gen 838
gen 839
mp 24 781 840
intro 841
+ 102 5
= 373 843
imp 14 844
all 845
= 211 2
ind 14
= 213 1
+ 0 5
= 1 850
refl 2
law 852
subst 851 2 1 677 853
subst 849 1 2 854 217
mp 847 848 855
= 413 1
= 417 1
s 13
+ 6 17
= 1 860
spec 11 1 90
spec 10 5 862
refl 843
law 864
subst 861 843 859 863 865
= 417 102
refl 9
law 868
subst 867 8 13 90 869
subst 858 859 843 866 870
subst 857 9 843 871 471
intro 872
gen 873
mp 846 856 874
gen 875
mp 16 842 876
intro 877
+ 6 102
s 373
= 879 880
imp 10 881
all 882
+ 102 0
= 884 212
ind 10
+ 6 0
= 887 1
= 6 102
refl 102
law 890
subst 889 1 211 797 891
add0 102
law 893
subst 888 102 212 892 894
mp 885 886 895
+ 558 6
= 897 1
s 7
+ 558 5
s 900
= 901 1
s 9
s 417
= 904 102
refl 903
law 906
subst 905 9 373 819 907
= 901 102
refl 899
law 910
subst 909 7 9 90 911
subst 902 903 880 908 912
addS 6 1
law 914
subst 898 899 880 913 915
intro 916
gen 917
mp 883 896 918
gen 919
mp 12 878 920
intro 921
+ 0 102
= 923 102
imp 3 924
all 925
+ 0 0
= 927 0
ind 3
add0 0
law 930
mp 928 929 931
+ 0 6
= 933 1
s 2
s 850
= 936 102
refl 935
law 938
subst 937 2 1 90 939
addS 0 1
law 941
subst 934 935 102 940 942
intro 943
gen 944
mp 926 932 945
mp 4 922 946"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, ((((n0 * n0) + n1) = (n0 * n0)) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ (n0 * n0)) + n1) = ((Nat.succ n0) * (Nat.succ n0))) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((n0 * n0) + n1) = (n0 * n0))) ∧ (∃ n1 : Nat, (((Nat.succ (n0 * n0)) + n1) = ((Nat.succ n0) * (Nat.succ n0)))))) :=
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
