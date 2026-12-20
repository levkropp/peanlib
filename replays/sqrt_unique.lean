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
  peanis_table% "v n2
* 0 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
v n1
* 21 21
+ 22 2
= 23 4
imp 24 6
all 25
imp 26 6
s 21
* 28 28
= 11 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 27 34
imp 35 6
= 21 2
imp 36 37
imp 20 38
all 39
all 40
all 41"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
v n4
+ 117 1
= 118 102
imp 119 89
all 120
imp 121 89
* 117 17
+ 123 1
* 102 5
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
s 17
+ 136 1
= 137 6
imp 138 89
all 139
imp 140 89
imp 98 141
all 142
all 143
= 7 5
imp 145 89
all 146
imp 147 89
imp 148 89
all 149
= 1 0
imp 151 89
s 1
= 5 153
imp 154 89
all 155
imp 156 89
imp 152 157
all 158
imp 98 89
= 8 17
imp 161 89
all 162
imp 163 89
imp 160 164
all 165
all 166
imp 94 89
= 137 5
imp 169 89
all 170
imp 171 89
imp 168 172
imp 98 173
all 174
all 175
imp 164 94
imp 98 177
all 178
all 179
= 7 17
imp 181 89
all 182
imp 183 89
imp 160 184
all 185
all 186
imp 172 89
imp 188 164
all 189
all 190
* 17 17
+ 192 1
= 193 102
imp 194 89
all 195
imp 196 89
* 5 5
+ 198 1
= 199 102
imp 200 89
all 201
imp 202 89
s 102
+ 204 1
* 6 6
= 205 206
imp 207 89
all 208
imp 209 89
imp 210 89
imp 203 211
imp 212 89
imp 213 98
imp 197 214
all 215
all 216
all 217
= 8 102
imp 219 89
all 220
imp 221 89
= 17 1
imp 222 223
imp 111 224
hyp
spec 179 5 226
spec 225 1 227
* 102 102
+ 229 1
= 230 117
imp 231 89
all 232
imp 233 89
= 199 117
imp 235 89
all 236
imp 237 89
s 117
+ 239 1
= 240 206
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
imp 247 111
imp 234 248
v n5
= 193 250
imp 251 89
all 252
imp 253 89
= 199 250
imp 255 89
all 256
imp 257 89
s 250
+ 259 1
= 260 206
imp 261 89
all 262
imp 263 89
imp 264 89
imp 258 265
imp 266 89
imp 267 98
imp 254 268
all 269
spec 217 17 226
spec 270 5 271
spec 249 1 272
* 136 136
= 205 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 197 279
mp 197 226 226
intro 281
intro 282
mp 280 226 283
intro 284
dne 285
mp 197 273 286
mp 213 287 226
mp 98 228 288
imp 280 89
= 193 117
imp 291 89
all 292
imp 293 89
imp 247 98
imp 294 295
spec 270 1 271
spec 296 5 297
mp 203 226 226
intro 299
intro 300
mp 212 226 301
intro 302
dne 303
mp 203 298 304
mp 290 305 226
mp 164 289 306
intro 307
intro 308
gen 309
gen 310
gen 311
intro 312
imp 184 89
spec 190 1 226
spec 189 5 315
= 205 102
imp 317 89
all 318
imp 319 89
spec 149 17 226
+ 206 1
= 322 102
imp 323 89
all 324
imp 325 89
= 240 274
imp 327 89
all 328
imp 329 89
+ 274 1
= 331 5
imp 332 89
all 333
imp 334 89
= 240 5
imp 336 89
all 337
imp 338 89
imp 335 339
imp 330 340
= 260 17
imp 342 89
all 343
imp 344 89
= 260 5
imp 346 89
all 347
imp 348 89
imp 98 349
imp 345 350
all 351
* 153 153
spec 115 136 226
spec 352 353 354
spec 341 17 355
mp 210 226 226
intro 357
intro 358
mp 212 226 359
intro 360
dne 361
mp 210 356 362
= 322 192
imp 364 89
all 365
imp 366 89
= 331 229
imp 368 89
all 369
imp 370 89
= 230 5
imp 372 89
all 373
imp 374 89
imp 375 335
imp 371 376
* 204 204
+ 378 1
= 379 17
imp 380 89
all 381
imp 382 89
= 379 5
imp 384 89
all 385
imp 386 89
imp 98 387
imp 383 388
all 389
spec 115 353 226
spec 390 198 391
spec 377 17 392
= 137 102
imp 394 89
all 395
imp 396 89
= 331 125
imp 398 89
all 399
imp 400 89
imp 172 401
imp 397 402
= 205 117
imp 404 89
all 405
imp 406 89
* 204 17
+ 408 1
* 117 5
= 409 410
imp 411 89
all 412
imp 413 89
imp 98 414
imp 407 415
all 416
= 240 102
imp 418 89
all 419
imp 420 89
* 239 17
+ 422 1
= 423 125
imp 424 89
all 425
imp 426 89
imp 98 427
imp 421 428
all 429
all 430
spec 134 153 226
spec 431 5 432
spec 417 153 433
spec 403 5 434
mp 184 435 226
mp 184 436 226
mp 367 393 437
mp 197 438 226
mp 326 363 439
mp 320 321 440
intro 441
mp 314 316 442
intro 443
intro 444
gen 445
gen 446
gen 447
mp 218 313 448
intro 449
imp 164 89
spec 186 1 226
spec 185 5 452
mp 451 453 226
mp 172 226 454
intro 455
dne 456
intro 457
gen 458
gen 459
mp 191 450 460
intro 461
= 1 5
imp 463 89
spec 175 1 226
spec 174 5 465
imp 111 89
imp 467 222
spec 166 5 226
spec 468 1 469
mp 160 470 226
mp 164 466 471
imp 223 111
spec 100 5 226
spec 473 1 474
refl 1
law 476
subst 463 1 5 226 477
mp 94 475 478
mp 98 226 479
intro 480
mp 464 472 481
intro 482
gen 483
gen 484
mp 187 462 485
intro 486
= 137 17
imp 488 89
all 489
imp 490 89
spec 149 5 226
= 205 17
imp 493 89
all 494
imp 495 89
= 205 5
imp 497 89
all 498
imp 499 89
imp 98 500
imp 496 501
= 240 17
imp 503 89
all 504
imp 505 89
imp 98 339
imp 506 507
all 508
spec 115 6 226
spec 509 1 510
spec 502 5 511
imp 223 89
imp 513 500
imp 111 514
spec 175 5 226
spec 515 1 516
mp 98 517 226
mp 168 518 226
mp 172 512 519
mp 164 520 226
mp 491 492 521
intro 522
dne 523
intro 524
intro 525
gen 526
gen 527
mp 180 487 528
intro 529
spec 158 1 226
mp 152 531 226
spec 419 1 226
+ 239 5
= 534 1
+ 102 5
= 1 102
+ 117 17
= 1 538
refl 536
law 540
subst 539 536 17 226 541
refl 17
law 543
subst 537 17 536 542 544
= 534 118
= 1 17
refl 5
law 548
subst 547 5 153 226 549
+ 1 102
+ 51 551
+ 102 153
+ 117 6
= 1 554
= 554 1
+ 51 1
+ 102 557
+ 51 5
+ 117 559
= 560 1
+ 51 103
+ 117 5
+ 51 563
= 564 557
+ 1 117
= 118 566
spec 15 102 226
spec 567 1 568
refl 562
law 570
subst 565 103 551 569 571
+ 117 557
+ 51 118
= 573 574
+ 250 8
+ 250 1
+ 5 577
= 576 578
all 579
spec 34 102 226
spec 580 51 581
spec 575 1 582
subst 561 562 552 572 583
= 554 118
= 6 1
+ 1 51
spec 15 1 226
spec 14 51 588
+ 5 51
= 1 590
= 590 1
+ 1 0
s 593
+ 5 0
s 595
= 596 153
add0 1
law 598
refl 594
law 600
subst 597 593 1 599 601
addS 1 0
law 603
subst 592 594 153 602 604
refl 587
law 606
subst 591 587 153 605 607
subst 586 587 557 589 608
refl 553
law 610
subst 585 153 557 609 611
subst 556 558 552 584 612
subst 555 553 552 613 611
+ 51 102
+ 615 1
+ 51 117
+ 617 5
= 618 1
+ 617 1
= 620 574
+ 559 1
+ 51 8
= 622 623
all 624
spec 23 51 226
spec 625 102 626
spec 621 1 627
subst 619 562 552 572 628
= 534 13
= 239 1
+ 102 51
spec 567 51 568
+ 117 51
= 1 634
= 634 1
+ 102 0
s 637
+ 117 0
s 639
= 640 153
add0 102
law 642
refl 638
law 644
subst 641 637 102 643 645
addS 102 0
law 647
subst 636 638 204 646 648
refl 632
law 650
subst 635 632 204 649 651
subst 631 632 615 633 652
refl 205
law 654
subst 630 204 615 653 655
subst 535 616 552 629 656
subst 535 552 553 614 657
subst 546 153 5 550 658
subst 535 536 17 545 659
mp 493 533 660
intro 661
mp 421 226 662
intro 663
gen 664
mp 156 532 665
intro 666
dne 667
mp 496 226 668
intro 669
= 102 1
= 102 103
subst 463 1 0 226 477
= 1 637
+ 17 0
add0 17
law 676
refl 675
law 678
subst 674 675 17 677 679
subst 672 0 1 673 680
subst 671 25 5 226 681
mp 37 226 682
intro 683
dne 684
mp 496 226 685
intro 686
mp 152 670 687
intro 688
dne 689
mp 496 226 690
intro 691
gen 692
mp 97 226 693
intro 694
dne 695
intro 696
intro 697
gen 698
gen 699
mp 176 530 700
intro 701
= 8 136
imp 703 89
all 704
imp 705 89
imp 188 706
all 707
imp 166 708
all 709
imp 92 89
= 8 0
imp 712 89
all 713
imp 714 89
imp 711 715
all 716
ind 166
spec 92 1 226
mp 92 226 719
intro 720
dne 721
intro 722
gen 723
mp 717 718 724
= 25 204
imp 726 89
all 727
imp 728 89
= 8 239
imp 730 89
all 731
imp 732 89
spec 143 1 226
spec 142 17 734
= 118 5
imp 736 89
all 737
imp 738 89
imp 739 89
= 8 117
imp 741 89
all 742
imp 743 89
imp 740 744
spec 745 1 226
= 240 6
imp 747 89
all 748
imp 749 89
imp 739 750
spec 143 17 226
spec 751 1 752
mp 111 753 226
subst 339 153 5 550 754
mp 496 226 755
intro 756
mp 467 746 757
mp 222 735 758
subst 733 153 5 550 759
mp 729 226 760
intro 761
gen 762
mp 156 532 763
intro 764
dne 765
mp 706 226 766
intro 767
= 8 204
imp 769 89
all 770
imp 771 89
spec 92 6 226
subst 772 0 1 673 773
mp 706 226 774
intro 775
mp 152 768 776
intro 777
dne 778
intro 779
gen 780
intro 781
gen 782
mp 710 725 783
mp 167 702 784
intro 785
= 153 0
imp 787 89
= 6 153
imp 789 89
all 790
imp 791 89
imp 788 792
imp 158 793
all 794
= 0 0
imp 796 89
= 0 153
imp 798 89
all 799
imp 800 89
imp 797 801
ind 158
refl 0
law 804
mp 796 226 805
intro 806
dne 807
intro 808
mp 802 803 809
= 153 153
spec 790 1 226
refl 153
law 813
mp 811 812 814
intro 815
intro 816
intro 817
gen 818
mp 795 810 819
mp 159 786 820
intro 821
nz 1
law 823
+ 5 153
= 825 595
+ 1 6
= 827 593
= 6 0
imp 828 829
+ 1 136
= 831 13
= 136 5
imp 832 833
all 834
spec 46 153 226
spec 835 0 836
spec 830 5 837
+ 17 6
= 839 1
+ 136 5
= 841 1
= 1 675
add0 5
law 844
refl 595
law 846
subst 843 595 5 845 847
subst 842 5 595 848 226
+ 51 13
= 1 841
+ 51 17
+ 852 5
= 853 1
+ 51 18
= 855 557
= 25 42
spec 15 5 226
spec 857 1 858
refl 623
law 860
subst 856 8 13 859 861
+ 852 1
+ 51 25
= 863 864
spec 625 5 626
spec 865 1 866
subst 854 623 850 862 867
= 841 13
= 136 1
spec 857 51 858
+ 17 51
= 1 872
= 872 1
s 675
= 875 153
refl 596
law 877
subst 876 595 5 845 878
addS 5 0
law 880
subst 874 596 6 879 881
refl 590
law 883
subst 873 590 6 882 884
subst 870 590 559 871 885
refl 7
law 887
subst 869 6 559 886 888
subst 842 622 850 868 889
subst 851 7 850 890 888
+ 5 557
+ 17 559
= 893 1
+ 17 557
= 895 864
+ 102 8
+ 5 103
= 897 898
all 899
spec 34 5 226
spec 900 51 901
spec 896 1 902
subst 894 623 850 862 903
= 839 25
refl 825
law 906
subst 905 153 557 609 907
subst 840 892 850 904 908
subst 840 850 7 891 909
subst 840 7 595 849 910
mp 826 838 911
mp 787 824 912
mp 89 226 913
intro 914
gen 915
mp 147 226 916
intro 917
dne 918
intro 919
gen 920
mp 150 822 921
intro 922
= 205 136
imp 924 89
all 925
imp 926 89
spec 925 1 226
+ 204 5
= 929 153
= 1 536
refl 25
law 932
subst 931 25 5 226 933
subst 547 5 25 934 549
= 929 1
+ 51 42
s 25
s 536
= 1 939
= 939 1
+ 42 51
+ 5 102
+ 943 51
= 944 1
+ 1 852
= 892 623
spec 34 1 226
spec 33 51 948
spec 947 17 949
+ 1 872
+ 5 632
= 952 8
= 103 551
spec 15 17 226
spec 954 51 955
refl 951
law 957
subst 953 872 852 956 958
+ 943 1
= 960 898
spec 23 1 226
spec 22 17 962
spec 961 51 963
subst 945 951 946 959 964
subst 945 946 937 950 965
s 42
= 1 944
+ 42 0
s 969
+ 943 0
s 971
= 972 153
add0 42
law 974
refl 970
law 976
subst 973 969 42 975 977
addS 42 0
law 979
subst 945 970 967 978 980
refl 942
law 982
subst 968 942 967 981 983
= 939 153
spec 954 1 955
refl 938
law 987
subst 985 25 42 986 988
subst 941 967 942 984 989
subst 941 942 937 966 990
subst 940 938 937 991 988
+ 615 5
= 993 1
+ 51 536
= 995 557
refl 864
law 997
subst 996 25 42 986 998
= 616 562
spec 625 17 626
spec 1000 1 1001
subst 994 864 937 999 1002
= 929 13
= 204 1
= 1 632
= 632 1
= 638 153
refl 875
law 1009
subst 1008 675 17 677 1010
addS 17 0
law 1012
subst 1007 875 136 1011 1013
refl 872
law 1015
subst 1006 872 136 1014 1016
subst 1005 872 852 956 1017
refl 137
law 1019
subst 1004 136 852 1018 1020
subst 936 863 937 1003 1021
subst 936 937 938 992 1022
subst 930 25 5 935 1023
mp 138 928 1024
intro 1025
mp 927 226 1026
intro 1027
gen 1028
mp 97 226 1029
intro 1030
dne 1031
intro 1032
gen 1033
gen 1034
mp 144 923 1035
intro 1036
* 250 102
+ 1038 1
= 1039 123
imp 1040 89
all 1041
imp 1042 89
v n6
* 1044 117
+ 1045 1
= 1046 1038
imp 1047 89
all 1048
imp 1049 89
* 5 102
* 117 1
+ 1051 1052
+ 1038 1053
= 1054 123
spec 1048 1053 226
* 17 117
+ 1057 64
+ 1045 1058
* 1 102
= 1059 1060
+ 250 5
= 1 250
+ 1044 17
= 1 1064
refl 1062
law 1066
subst 1065 1062 117 226 1067
refl 117
law 1069
subst 1063 117 1062 1068 1070
* 1064 5
+ 1057 1072
+ 1045 1073
* 1064 1
= 1074 1075
= 1 563
refl 103
law 1078
subst 1077 103 17 226 1079
subst 537 17 103 1080 544
= 1074 1
* 1 250
* 102 250
+ 1051 1084
+ 1083 1085
+ 64 1086
* 1062 103
* 1064 563
= 1 1089
= 1089 1
+ 5 250
* 1092 551
+ 17 1044
+ 5 117
* 1094 1095
= 1096 1
+ 64 1051
+ 1083 1084
+ 1098 1099
* 5 17
+ 1101 1057
* 5 1044
* 117 1044
+ 1103 1104
+ 1102 1105
= 1106 1
+ 1051 1099
+ 64 1108
+ 1057 1105
+ 1101 1110
+ 1101 1
= 1111 1112
+ 1103 1
+ 1057 1114
+ 1057 1
+ 1103 1116
= 1115 1117
+ 1084 8
+ 1084 1
+ 5 1120
= 1119 1121
all 1122
spec 34 1051 226
spec 1123 1083 1124
spec 1118 1084 1125
refl 1109
law 1127
subst 1113 1108 1086 1126 1128
+ 1102 1
+ 1101 1116
= 1130 1131
* 17 102
+ 1133 5
+ 1134 1
+ 1133 8
= 1135 1136
all 1137
spec 23 64 226
spec 1138 1051 1139
spec 1132 1099 1140
subst 1107 1109 1087 1129 1141
* 5 551
* 250 551
+ 1143 1144
* 17 1095
* 1044 1095
+ 1146 1147
= 1148 1
+ 1098 1144
+ 1102 1147
= 1151 1130
= 1147 1
* 250 1
+ 1154 1038
* 1044 5
+ 1156 1045
= 1157 1
+ 1083 1038
+ 1103 1045
= 1160 1114
* 1044 1
* 1 1044
= 1162 1163
spec 66 250 226
spec 1164 102 1165
refl 1159
law 1167
subst 1161 1038 1084 1166 1168
+ 1 1045
= 1157 1170
spec 1164 1 1165
refl 1155
law 1173
subst 1171 1154 1083 1172 1174
subst 1158 1159 1099 1169 1175
* 1044 8
+ 1156 1162
= 1177 1178
v n7
* 1180 8
* 1180 5
* 1180 1
+ 1182 1183
= 1181 1184
all 1185
spec 74 250 226
spec 1186 1 1187
spec 1179 102 1188
subst 1153 1155 1099 1176 1189
refl 1150
law 1191
subst 1152 1144 1099 1190 1192
+ 1 1147
= 1148 1194
= 1146 1
+ 59 1051
+ 69 1057
+ 1 1057
= 1198 1199
* 1 17
= 70 1201
spec 66 5 226
spec 1202 1 1203
refl 1197
law 1205
subst 1200 59 64 1204 1206
* 102 8
* 102 1
+ 125 1209
= 1208 1210
all 1211
spec 74 5 226
spec 1212 1 1213
spec 72 102 1214
subst 1196 1197 1098 1207 1215
refl 1145
law 1217
subst 1195 1143 1098 1216 1218
subst 1149 1150 1100 1193 1219
* 1094 1
+ 70 1162
= 1221 1222
* 536 1
+ 1209 59
= 1224 1225
all 1226
spec 80 5 226
spec 1227 250 1228
spec 1223 551 1229
subst 1097 1145 1100 1220 1230
subst 1097 1100 1087 1142 1231
* 1092 103
* 1094 563
= 1234 1221
refl 1233
law 1236
subst 1235 103 551 569 1237
* 1 563
= 1089 1239
+ 1044 1
+ 1 1044
= 1241 1242
spec 15 250 226
spec 1243 5 1244
refl 1088
law 1246
subst 1240 1062 1092 1245 1247
subst 1091 1233 1093 1238 1248
subst 1091 1093 1087 1232 1249
subst 1090 1088 1087 1250 1247
+ 1083 1051
+ 64 1252
+ 1084 1253
+ 1103 1057
+ 1101 1255
+ 1104 1256
= 1257 1
+ 1084 1252
+ 64 1259
+ 1104 1255
+ 1101 1261
= 1262 1112
= 1261 1
+ 1084 1051
+ 1083 1265
+ 1104 1057
+ 1103 1267
= 1268 1114
+ 1104 1
+ 1 1104
= 1270 1271
spec 15 1084 226
spec 1272 1051 1273
refl 1266
law 1275
subst 1269 1265 1085 1274 1276
+ 1104 1114
+ 1103 1270
= 1278 1279
* 250 1180
+ 1281 8
+ 1281 1
+ 5 1283
= 1282 1284
all 1285
spec 34 1084 226
spec 1286 1083 1287
spec 1280 1051 1288
subst 1264 1266 1086 1277 1289
refl 1260
law 1291
subst 1263 1259 1086 1290 1292
+ 1104 1112
+ 1101 1270
= 1294 1295
spec 1286 64 1287
spec 1296 1252 1297
subst 1258 1260 1087 1293 1298
* 1062 1
+ 1051 1300
+ 1084 1301
+ 1104 1073
= 1303 1270
= 1073 1
+ 64 1083
+ 1051 1306
+ 1101 1103
+ 1057 1308
= 1309 1
+ 1051 1083
+ 64 1311
+ 1057 1103
+ 1101 1313
= 1314 1112
= 1116 1199
spec 15 1051 226
spec 1316 1083 1317
refl 1312
law 1319
subst 1315 1311 1252 1318 1320
+ 1057 1112
= 1322 1131
spec 1123 64 1124
spec 1323 1083 1324
subst 1310 1312 1253 1321 1325
= 1073 1116
= 1072 1
* 1092 1
* 1094 5
= 1330 1
+ 59 1154
+ 69 1156
= 1333 1
+ 64 1154
+ 1101 1156
= 1336 1112
refl 1335
law 1338
subst 1337 1154 1083 1172 1339
+ 1 1156
= 1333 1341
refl 1332
law 1343
subst 1342 59 64 1204 1344
subst 1334 1335 1306 1340 1345
spec 1223 1 1229
subst 1331 1332 1306 1346 1347
= 1072 64
refl 1300
law 1350
subst 1349 1062 1092 1245 1351
subst 1328 1329 1306 1348 1352
refl 1301
law 1354
subst 1327 1300 1306 1353 1355
subst 1305 1307 1253 1326 1356
refl 1302
law 1358
subst 1304 1301 1253 1357 1359
+ 1 1073
= 1074 1361
+ 1038 1301
refl 1363
law 1364
subst 1362 1038 1084 1166 1365
subst 1082 1302 1254 1360 1366
subst 1082 1254 1087 1299 1367
subst 1082 1087 1088 1251 1368
subst 1076 103 17 1081 1369
subst 1061 1062 117 1071 1370
mp 1055 1056 1371
intro 1372
mp 1050 226 1373
intro 1374
gen 1375
mp 106 226 1376
intro 1377
dne 1378
mp 1043 226 1379
intro 1380
gen 1381
mp 121 226 1382
intro 1383
dne 1384
intro 1385
intro 1386
gen 1387
gen 1388
gen 1389
gen 1390
mp 135 1037 1391
intro 1392
= 118 17
imp 1394 89
all 1395
imp 1396 89
= 577 102
imp 1398 89
all 1399
imp 1400 89
+ 117 8
= 1402 17
spec 1399 8 226
+ 250 18
= 1405 1
= 1405 13
= 1 117
+ 250 17
= 1 1409
refl 563
law 1411
subst 1410 563 102 226 1412
refl 102
law 1414
subst 1408 102 563 1413 1415
+ 1 1095
+ 563 1
+ 1409 5
= 1 1419
= 1419 1
+ 1095 1
+ 17 250
+ 1423 5
= 1424 1
+ 5 566
spec 900 1 901
spec 32 117 1427
+ 5 118
+ 17 1062
= 1430 25
+ 1 250
= 577 1432
spec 15 117 226
spec 1433 1 1434
refl 1429
law 1436
subst 1431 118 566 1435 1437
+ 1423 1
+ 17 577
= 1439 1440
+ 536 1
= 1442 897
all 1443
spec 23 5 226
spec 1444 117 1445
spec 1441 1 1446
subst 1425 1429 1426 1438 1447
subst 1425 1426 1417 1428 1448
= 1419 13
spec 1433 5 1434
refl 1418
law 1452
subst 1450 563 1095 1451 1453
subst 1421 1422 1417 1449 1454
subst 1420 1418 1417 1455 1453
+ 117 13
+ 5 17
+ 250 1458
= 1459 1
+ 1 563
+ 5 1409
= 1462 8
refl 1461
law 1464
subst 1463 563 1095 1451 1465
+ 1044 8
+ 5 1241
= 1467 1468
all 1469
spec 34 117 226
spec 1470 1 1471
spec 579 5 1472
subst 1460 1461 1417 1466 1473
= 1405 577
refl 1402
law 1476
subst 1475 8 13 859 1477
subst 1406 1457 1417 1474 1478
subst 1406 1417 1418 1456 1479
subst 1407 563 102 1416 1480
subst 1406 103 17 1081 1481
mp 1403 1404 1482
intro 1483
mp 1401 226 1484
intro 1485
gen 1486
mp 106 226 1487
intro 1488
dne 1489
mp 1397 226 1490
intro 1491
gen 1492
mp 106 226 1493
intro 1494
dne 1495
intro 1496
intro 1497
gen 1498
gen 1499
gen 1500
mp 116 1393 1501
intro 1502
= 595 1
spec 96 0 226
= 675 1
subst 1506 5 1 226 845
mp 1504 1505 1507
intro 1508
intro 1509
gen 1510
gen 1511
mp 101 1503 1512
intro 1513
spec 90 1 226
spec 3 1 226
mp 3 1515 1516
intro 1517
gen 1518
mp 93 1514 1519
intro 1520
* 69 153
* 5 153
* 17 1523
= 1522 1524
imp 84 1525
all 1526
* 59 0
* 1 0
* 5 1529
= 1528 1530
ind 84
* 69 0
= 1533 1
= 0 1
* 5 0
* 17 0
= 1537 70
= 1 1536
mul0 1
law 1540
refl 1529
law 1542
subst 1539 1529 0 1541 1543
refl 1536
law 1545
subst 1538 0 1529 1544 1546
= 1 1537
mul0 5
law 1549
subst 1548 1536 0 1550 1546
subst 1535 1536 1530 1547 1551
mul0 59
law 1553
subst 1534 0 1530 1552 1554
mp 1531 1532 1555
* 102 17
* 1557 6
= 1558 1
+ 82 69
* 1557 5
+ 1561 1557
= 1562 1
+ 83 69
* 102 69
+ 1565 1557
= 1566 1
+ 59 5
* 17 1568
+ 69 17
* 102 1570
= 1571 1209
* 17 6
= 1 1573
mulS 5 1
law 1575
refl 1523
law 1577
subst 1574 1523 1568 1576 1578
refl 1569
law 1580
subst 1572 1568 1523 1579 1581
= 1 1571
+ 69 1
* 102 1584
+ 1565 1209
= 1585 1586
* 117 8
+ 410 1052
= 1588 1589
all 1590
spec 74 17 226
spec 1591 59 1592
spec 1587 5 1593
subst 1583 1569 1564 1594 1581
subst 1567 1569 1524 1582 1595
+ 1 1557
= 1562 1597
refl 1560
law 1599
subst 1598 82 83 226 1600
subst 1563 1564 1524 1596 1601
mulS 69 1
law 1603
subst 1559 1560 1524 1602 1604
intro 1605
gen 1606
mp 1527 1556 1607
gen 1608
gen 1609
mp 87 1521 1610
intro 1611
+ 102 17
* 1613 5
= 1614 1
* 1 18
* 5 1613
= 1617 1
+ 1201 64
+ 1051 1101
= 1620 1
+ 70 64
+ 125 1101
+ 125 1
= 1623 1624
spec 66 1 226
spec 65 5 1626
refl 1622
law 1628
subst 1625 64 59 1627 1629
+ 1 1101
= 1620 1631
spec 65 17 1626
refl 1619
law 1634
subst 1632 1201 70 1633 1635
subst 1621 1622 77 1630 1636
* 5 103
+ 1051 59
= 1638 1639
spec 74 1 226
spec 73 17 1641
spec 1640 5 1642
subst 1618 1619 77 1637 1643
* 1613 1
* 1 1613
= 1645 1646
spec 66 18 226
spec 1647 1 1648
subst 1615 1616 77 1644 1649
gen 1650
gen 1651
gen 1652
mp 81 1612 1653
intro 1654
* 17 825
* 17 153
+ 69 1657
= 1656 1658
imp 72 1659
all 1660
* 5 593
+ 59 1536
= 1662 1663
ind 72
* 17 595
= 1666 1
= 69 1
+ 59 0
+ 69 0
= 1670 1584
refl 1669
law 1672
subst 1671 0 1536 1551 1673
= 1 1670
add0 59
law 1676
subst 1675 1669 59 1677 1673
subst 1668 1669 1663 1674 1678
= 1666 70
refl 1662
law 1681
subst 1680 593 1 599 1682
subst 1667 59 1663 1679 1683
mp 1664 1665 1684
* 102 839
= 1686 1
* 17 9
s 18
* 102 1689
= 1690 1
+ 68 17
* 102 18
+ 1693 102
= 1694 1
+ 71 17
+ 1557 125
+ 1697 102
= 1698 1
+ 70 17
+ 69 1700
+ 125 102
+ 1557 1702
+ 1557 1
= 1703 1704
* 102 6
= 1 1706
mulS 17 1
law 1708
refl 1657
law 1710
subst 1707 1657 1700 1709 1711
refl 1701
law 1713
subst 1705 1700 1657 1712 1714
+ 1697 1
+ 1557 1624
= 1716 1717
* 117 102
+ 1719 5
+ 1720 1
+ 1719 8
= 1721 1722
all 1723
spec 23 69 226
spec 1724 70 1725
spec 1718 17 1726
subst 1699 1701 1658 1715 1727
= 1694 551
refl 1692
law 1730
subst 1729 68 71 226 1731
subst 1695 1696 1658 1728 1732
mulS 17 8
law 1734
subst 1691 1692 1658 1733 1735
= 1686 1209
addS 5 1
law 1738
refl 1656
law 1740
subst 1737 825 9 1739 1741
subst 1687 1688 1658 1736 1742
intro 1743
gen 1744
mp 1661 1685 1745
gen 1746
gen 1747
mp 75 1655 1748
intro 1749
* 153 5
= 1523 1751
imp 65 1752
all 1753
= 1529 48
ind 65
= 1536 1
* 0 5
= 1 1758
spec 49 1 226
refl 48
law 1761
subst 1759 48 0 1760 1762
subst 1757 0 48 1763 1541
mp 1755 1756 1764
= 1573 1
= 1570 1
+ 64 5
* 6 17
= 1 1769
spec 62 1 226
spec 61 5 1771
refl 1751
law 1773
subst 1770 1751 1768 1772 1774
= 1570 42
refl 1568
law 1777
subst 1776 59 64 226 1778
subst 1767 1768 1751 1775 1779
subst 1766 1568 1751 1780 1576
intro 1781
gen 1782
mp 1754 1765 1783
gen 1784
mp 67 1750 1785
intro 1786
* 6 153
+ 1523 153
= 1788 1789
imp 61 1790
all 1791
* 153 0
+ 1529 0
= 1793 1794
ind 61
* 6 0
= 1797 1
+ 1536 0
= 1 1799
add0 1529
law 1801
refl 1794
law 1803
subst 1800 1794 1529 1802 1804
subst 1535 1529 1794 1805 1544
mul0 153
law 1807
subst 1798 0 1794 1806 1808
mp 1795 1796 1809
* 136 6
= 1811 1
+ 58 6
* 136 5
+ 1814 136
= 1815 1
+ 60 6
+ 69 5
+ 1818 136
= 1819 1
+ 60 5
s 1821
+ 1818 17
s 1823
= 1824 1
+ 1568 1
s 1826
+ 1570 5
s 1828
= 1829 1
+ 1568 153
+ 1570 6
= 1832 827
refl 1831
law 1834
subst 1833 1568 1523 1579 1835
= 1 1832
addS 1568 1
law 1838
subst 1837 1831 1827 1839 1835
subst 1830 1831 1789 1836 1840
= 1824 153
+ 1818 1
+ 1584 5
= 1843 1844
+ 1557 5
+ 1846 1
+ 1704 5
= 1847 1848
all 1849
spec 29 59 226
spec 1850 1 1851
spec 1845 5 1852
refl 1822
law 1854
subst 1842 1821 1826 1853 1855
subst 1825 1827 1789 1841 1856
addS 60 5
law 1858
subst 1820 1822 1789 1857 1859
= 1815 831
refl 1813
law 1862
subst 1861 58 60 226 1863
subst 1816 1817 1789 1860 1864
mulS 6 1
law 1866
subst 1812 1813 1789 1865 1867
intro 1868
gen 1869
mp 1792 1810 1870
gen 1871
mp 63 1787 1872
intro 1873
* 51 153
= 1875 153
imp 56 1876
all 1877
* 51 0
= 1879 0
ind 56
mul0 51
law 1882
mp 1880 1881 1883
* 51 6
= 1885 1
+ 55 51
* 51 5
+ 1888 51
= 1889 1
+ 55 0
s 1891
+ 1888 0
s 1893
= 1894 1
s 55
s 1888
= 1897 153
refl 1896
law 1899
subst 1898 55 1 226 1900
= 1894 153
add0 55
law 1903
refl 1892
law 1905
subst 1902 1891 55 1904 1906
subst 1895 1896 153 1901 1907
addS 55 0
law 1909
subst 1890 1892 153 1908 1910
mulS 51 1
law 1912
subst 1886 1887 153 1911 1913
intro 1914
gen 1915
mp 1878 1884 1916
mp 57 1874 1917
intro 1918
* 5 51
= 1920 1
+ 1529 1
+ 1536 5
= 1923 1
= 1923 13
refl 1922
law 1926
subst 1925 1529 0 1541 1927
subst 1924 2 1 1516 1928
mulS 1 0
law 1930
subst 1921 1922 1 1929 1931
gen 1932
mp 54 1919 1933
intro 1934
* 0 153
= 1936 0
imp 49 1937
all 1938
* 0 0
= 1940 0
ind 49
mul0 0
law 1943
mp 1941 1942 1944
* 0 6
= 1946 1
+ 48 0
+ 1758 0
= 1949 1
add0 48
law 1951
subst 1950 48 0 226 1952
mulS 0 1
law 1954
subst 1947 1948 0 1953 1955
intro 1956
gen 1957
mp 1939 1945 1958
mp 50 1935 1959
intro 1960
= 103 25
= 102 17
imp 1962 1963
= 118 8
= 117 5
imp 1965 1966
all 1967
spec 40 17 226
spec 1968 5 1969
spec 1964 1 1970
= 536 1
= 943 1
spec 14 5 588
subst 1973 13 8 1974 226
subst 1972 42 8 1975 986
mp 36 1971 1976
intro 1977
gen 1978
gen 1979
gen 1980
mp 47 1961 1981
intro 1982
+ 17 153
= 1984 825
imp 1985 37
imp 38 1986
all 1987
= 595 593
imp 1989 94
ind 38
subst 1506 593 1 599 226
subst 223 595 1 1992 848
intro 1993
mp 1990 1991 1994
= 938 9
inj 25 8
law 1997
+ 102 6
= 1999 1
subst 2000 825 9 1739 226
= 1 1999
addS 17 1
law 2003
refl 1984
law 2005
subst 2002 1984 938 2004 2006
subst 941 1984 9 2001 2007
mp 1996 1998 2008
mp 36 226 2009
intro 2010
intro 2011
gen 2012
mp 1988 1995 2013
gen 2014
gen 2015
mp 41 1983 2016
intro 2017
+ 102 18
= 2019 1
+ 1613 5
= 2021 1
+ 1458 1
+ 17 102
+ 2024 1
+ 17 103
= 2025 2026
spec 1444 17 1445
spec 2027 1 2028
= 2021 13
spec 954 5 955
refl 19
law 2032
subst 2030 18 1458 2031 2033
subst 2022 2023 31 2029 2034
= 1 2021
+ 1613 1
+ 102 25
= 2037 2038
= 1418 1402
all 2040
spec 23 17 226
spec 2041 5 2042
spec 2039 1 2043
subst 2036 19 20 2044 2033
subst 2020 19 31 2035 2045
gen 2046
gen 2047
gen 2048
mp 35 2018 2049
intro 2050
+ 17 13
+ 536 17
= 1 2053
spec 2041 1 2042
spec 1443 5 2055
refl 26
law 2057
subst 2054 26 2052 2056 2058
= 2019 103
refl 20
law 2061
subst 2060 8 13 859 2062
subst 2020 2052 26 2059 2063
subst 2022 20 26 2064 2044
gen 2065
gen 2066
gen 2067
mp 30 2051 2068
intro 2069
+ 18 153
+ 17 825
= 2071 2072
imp 21 2073
all 2074
+ 8 0
+ 5 593
= 2076 2077
ind 21
+ 18 0
= 2080 1
= 18 25
= 1 595
refl 593
law 2084
subst 2083 593 1 599 2085
refl 8
law 2087
subst 2082 1 593 2086 2088
add0 8
law 2090
subst 2081 8 2077 2089 2091
mp 2078 2079 2092
+ 1613 6
= 2094 1
s 19
s 2021
= 2097 1
s 20
s 2019
= 2100 1
+ 17 9
+ 102 1689
= 2103 103
= 1 839
subst 2105 825 9 1739 907
refl 2102
law 2107
subst 2104 9 825 2106 2108
= 1 2103
addS 17 8
law 2111
subst 2110 2102 2099 2112 2108
subst 2101 2102 2072 2109 2113
= 2097 153
refl 2096
law 2116
subst 2115 19 20 226 2117
subst 2098 2099 2072 2114 2118
addS 18 1
law 2120
subst 2095 2096 2072 2119 2121
intro 2122
gen 2123
mp 2075 2093 2124
gen 2125
gen 2126
mp 24 2070 2127
intro 2128
+ 153 5
= 825 2130
imp 14 2131
all 2132
= 593 2
ind 14
+ 0 5
= 1 2136
refl 2
law 2138
subst 2137 2 1 1516 2139
subst 1504 1 2 2140 599
mp 2134 2135 2141
= 1689 1
s 13
+ 6 17
= 1 2145
spec 11 1 226
spec 10 5 2147
refl 2130
law 2149
subst 2146 2130 2144 2148 2150
= 1689 153
refl 9
law 2153
subst 2152 8 13 226 2154
subst 2143 2144 2130 2151 2155
subst 840 9 2130 2156 1739
intro 2157
gen 2158
mp 2133 2142 2159
gen 2160
mp 16 2129 2161
intro 2162
+ 6 153
s 825
= 2164 2165
imp 10 2166
all 2167
+ 153 0
= 2169 594
ind 10
+ 6 0
= 2172 1
subst 789 1 593 2086 814
add0 153
law 2175
subst 2173 153 594 2174 2176
mp 2170 2171 2177
+ 136 6
= 2179 1
s 7
s 841
= 2182 1
s 9
s 1689
= 2185 153
refl 2184
law 2187
subst 2186 9 825 2106 2188
= 2182 153
refl 2181
law 2191
subst 2190 7 9 226 2192
subst 2183 2184 2165 2189 2193
addS 6 1
law 2195
subst 2180 2181 2165 2194 2196
intro 2197
gen 2198
mp 2168 2178 2199
gen 2200
mp 12 2163 2201
intro 2202
+ 0 153
= 2204 153
imp 3 2205
all 2206
+ 0 0
= 2208 0
ind 3
add0 0
law 2211
mp 2209 2210 2212
+ 0 6
= 2214 1
s 2
s 2136
= 2217 153
refl 2216
law 2219
subst 2218 2 1 226 2220
addS 0 1
law 2222
subst 2215 2216 153 2221 2223
intro 2224
gen 2225
mp 2207 2213 2226
mp 4 2203 2227"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (n1 = n2)))))) :=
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
