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
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
= 10 0
imp 8 11
+ 3 1
= 13 0
imp 14 5
all 15
imp 16 5
z
= 1 18
imp 17 19
imp 20 5
imp 12 21
imp 22 5
imp 23 5
all 24
imp 25 5
all 26
all 27"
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
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
s 17
+ 113 1
= 114 6
imp 115 89
all 116
imp 117 89
imp 103 118
all 119
all 120
= 7 5
imp 122 89
all 123
imp 124 89
imp 125 89
all 126
= 1 0
imp 128 89
s 1
= 5 130
imp 131 89
all 132
imp 133 89
imp 129 134
all 135
imp 103 89
= 8 17
imp 138 89
all 139
imp 140 89
imp 137 141
all 142
all 143
= 5 1
imp 145 89
= 114 5
imp 147 89
all 148
imp 149 89
imp 146 150
imp 103 151
all 152
all 153
imp 141 145
imp 103 155
all 156
all 157
= 25 94
imp 159 89
all 160
imp 161 89
imp 162 138
imp 99 128
imp 164 89
imp 163 165
imp 166 89
imp 167 89
all 168
imp 169 89
hyp
imp 107 89
= 8 94
imp 173 89
all 174
imp 175 89
imp 172 176
spec 143 5 171
spec 177 1 178
mp 137 179 171
v n4
= 95 181
imp 182 89
all 183
imp 184 89
imp 185 159
+ 181 1
= 187 94
imp 188 89
all 189
imp 190 89
imp 191 128
imp 192 89
imp 186 193
imp 194 89
imp 195 89
all 196
imp 197 89
spec 196 1 171
intro 171
mp 163 171 200
mp 99 171 171
intro 202
dne 203
intro 204
mp 164 201 205
intro 206
mp 167 199 207
intro 208
mp 198 171 209
intro 210
gen 211
mp 140 180 212
intro 213
dne 214
mp 170 171 215
intro 216
+ 1 0
= 218 5
imp 141 219
= 0 0
imp 103 221
imp 222 89
imp 220 223
imp 224 89
spec 168 0 171
+ 5 0
= 227 1
spec 157 1 171
spec 156 5 229
mp 141 230 171
mp 103 231 171
add0 1
law 233
subst 228 1 5 232 234
intro 235
mp 220 171 236
refl 0
law 238
intro 239
mp 222 237 240
intro 241
mp 225 226 242
intro 243
mp 170 171 244
intro 245
mp 137 217 246
intro 247
dne 248
gen 249
gen 250
intro 251
= 114 17
imp 253 89
all 254
imp 255 89
spec 126 5 171
s 94
+ 258 1
= 259 17
imp 260 89
all 261
imp 262 89
= 259 5
imp 264 89
all 265
imp 266 89
imp 103 267
imp 263 268
s 181
+ 270 1
= 271 17
imp 272 89
all 273
imp 274 89
= 271 5
imp 276 89
all 277
imp 278 89
imp 103 279
imp 275 280
all 281
spec 111 6 171
spec 282 1 283
spec 269 5 284
= 17 1
imp 286 89
imp 287 267
imp 107 288
spec 153 5 171
spec 289 1 290
mp 103 291 171
mp 146 292 171
mp 150 285 293
mp 141 294 171
mp 256 257 295
intro 296
dne 297
intro 298
intro 299
gen 300
gen 301
mp 158 252 302
intro 303
spec 135 1 171
mp 129 305 171
= 271 94
imp 307 89
all 308
imp 309 89
spec 308 1 171
+ 270 5
= 312 1
+ 94 5
= 1 94
+ 181 17
= 1 316
refl 314
law 318
subst 317 314 17 171 319
refl 17
law 321
subst 315 17 314 320 322
= 312 187
= 1 17
refl 5
law 326
subst 325 5 130 171 327
+ 1 94
+ 51 329
+ 94 130
+ 181 6
= 1 332
= 332 1
+ 51 1
+ 94 335
+ 51 5
+ 181 337
= 338 1
+ 51 95
+ 181 5
+ 51 341
= 342 335
+ 1 181
= 187 344
spec 15 94 171
spec 345 1 346
refl 340
law 348
subst 343 95 329 347 349
+ 181 335
+ 51 187
= 351 352
v n5
+ 354 8
+ 354 1
+ 5 356
= 355 357
all 358
spec 34 94 171
spec 359 51 360
spec 353 1 361
subst 339 340 330 350 362
= 332 187
= 6 1
+ 1 51
spec 15 1 171
spec 14 51 367
+ 5 51
= 1 369
= 369 1
s 218
s 227
= 373 130
refl 372
law 375
subst 374 218 1 234 376
addS 1 0
law 378
subst 371 372 130 377 379
refl 366
law 381
subst 370 366 130 380 382
subst 365 366 335 368 383
refl 331
law 385
subst 364 130 335 384 386
subst 334 336 330 363 387
subst 333 331 330 388 386
+ 51 94
+ 390 1
+ 51 181
+ 392 5
= 393 1
+ 392 1
= 395 352
+ 337 1
+ 51 8
= 397 398
all 399
spec 23 51 171
spec 400 94 401
spec 396 1 402
subst 394 340 330 350 403
= 312 13
= 270 1
+ 94 51
spec 345 51 346
+ 181 51
= 1 409
= 409 1
+ 94 0
s 412
+ 181 0
s 414
= 415 130
add0 94
law 417
refl 413
law 419
subst 416 412 94 418 420
addS 94 0
law 422
subst 411 413 258 421 423
refl 407
law 425
subst 410 407 258 424 426
subst 406 407 390 408 427
refl 259
law 429
subst 405 258 390 428 430
subst 313 391 330 404 431
subst 313 330 331 389 432
subst 324 130 5 328 433
subst 313 314 17 323 434
mp 260 311 435
intro 436
mp 310 171 437
intro 438
gen 439
mp 133 306 440
intro 441
dne 442
mp 263 171 443
intro 444
= 94 1
= 94 95
= 1 5
refl 1
law 449
subst 448 1 0 171 450
= 1 412
+ 17 0
add0 17
law 454
refl 453
law 456
subst 452 453 17 455 457
subst 447 0 1 451 458
subst 446 25 5 171 459
mp 37 171 460
intro 461
dne 462
mp 263 171 463
intro 464
mp 129 445 465
intro 466
dne 467
mp 263 171 468
intro 469
gen 470
mp 102 171 471
intro 472
dne 473
intro 474
intro 475
gen 476
gen 477
mp 154 304 478
intro 479
imp 150 89
= 8 113
imp 482 89
all 483
imp 484 89
imp 481 485
all 486
imp 143 487
all 488
imp 92 89
= 8 0
imp 491 89
all 492
imp 493 89
imp 490 494
all 495
ind 143
spec 92 1 171
mp 92 171 498
intro 499
dne 500
intro 501
gen 502
mp 496 497 503
= 25 258
imp 505 89
all 506
imp 507 89
= 8 270
imp 509 89
all 510
imp 511 89
spec 120 1 171
spec 119 17 513
= 187 5
imp 515 89
all 516
imp 517 89
imp 518 89
= 8 181
imp 520 89
all 521
imp 522 89
imp 519 523
spec 524 1 171
= 271 6
imp 526 89
all 527
imp 528 89
imp 518 529
spec 120 17 171
spec 530 1 531
mp 107 532 171
subst 279 130 5 328 533
mp 263 171 534
intro 535
mp 172 525 536
mp 176 514 537
subst 512 130 5 328 538
mp 508 171 539
intro 540
gen 541
mp 133 306 542
intro 543
dne 544
mp 485 171 545
intro 546
= 8 258
imp 548 89
all 549
imp 550 89
spec 92 6 171
subst 551 0 1 451 552
mp 485 171 553
intro 554
mp 129 547 555
intro 556
dne 557
intro 558
gen 559
intro 560
gen 561
mp 489 504 562
mp 144 480 563
intro 564
= 130 0
imp 566 89
= 6 130
imp 568 89
all 569
imp 570 89
imp 567 571
imp 135 572
all 573
imp 221 89
= 0 130
imp 576 89
all 577
imp 578 89
imp 575 579
ind 135
mp 221 171 239
intro 582
dne 583
intro 584
mp 580 581 585
= 130 130
spec 569 1 171
refl 130
law 589
mp 587 588 590
intro 591
intro 592
intro 593
gen 594
mp 574 586 595
mp 136 565 596
intro 597
nz 1
law 599
+ 5 130
= 601 227
+ 1 6
= 603 218
= 6 0
imp 604 605
+ 1 113
= 607 13
= 113 5
imp 608 609
all 610
spec 46 130 171
spec 611 0 612
spec 606 5 613
+ 17 6
= 615 1
+ 113 5
= 617 1
= 1 453
add0 5
law 620
refl 227
law 622
subst 619 227 5 621 623
subst 618 5 227 624 171
+ 51 13
= 1 617
+ 51 17
+ 628 5
= 629 1
+ 51 18
= 631 335
= 25 42
spec 15 5 171
spec 633 1 634
refl 398
law 636
subst 632 8 13 635 637
+ 628 1
+ 51 25
= 639 640
spec 400 5 401
spec 641 1 642
subst 630 398 626 638 643
= 617 13
= 113 1
spec 633 51 634
+ 17 51
= 1 648
= 648 1
s 453
= 651 130
refl 373
law 653
subst 652 227 5 621 654
addS 5 0
law 656
subst 650 373 6 655 657
refl 369
law 659
subst 649 369 6 658 660
subst 646 369 337 647 661
refl 7
law 663
subst 645 6 337 662 664
subst 618 397 626 644 665
subst 627 7 626 666 664
+ 5 335
+ 17 337
= 669 1
+ 17 335
= 671 640
+ 94 8
+ 5 95
= 673 674
all 675
spec 34 5 171
spec 676 51 677
spec 672 1 678
subst 670 398 626 638 679
= 615 25
refl 601
law 682
subst 681 130 335 384 683
subst 616 668 626 680 684
subst 616 626 7 667 685
subst 616 7 227 625 686
mp 602 614 687
mp 566 600 688
mp 89 171 689
intro 690
gen 691
mp 124 171 692
intro 693
dne 694
intro 695
gen 696
mp 127 598 697
intro 698
= 259 113
imp 700 89
all 701
imp 702 89
spec 701 1 171
+ 258 5
= 705 130
= 1 314
refl 25
law 708
subst 707 25 5 171 709
subst 325 5 25 710 327
= 705 1
+ 51 42
s 25
s 314
= 1 715
= 715 1
+ 42 51
+ 5 94
+ 719 51
= 720 1
+ 1 628
= 668 398
spec 34 1 171
spec 33 51 724
spec 723 17 725
+ 1 648
+ 5 407
= 728 8
= 95 329
spec 15 17 171
spec 730 51 731
refl 727
law 733
subst 729 648 628 732 734
+ 719 1
= 736 674
spec 23 1 171
spec 22 17 738
spec 737 51 739
subst 721 727 722 735 740
subst 721 722 713 726 741
s 42
= 1 720
+ 42 0
s 745
+ 719 0
s 747
= 748 130
add0 42
law 750
refl 746
law 752
subst 749 745 42 751 753
addS 42 0
law 755
subst 721 746 743 754 756
refl 718
law 758
subst 744 718 743 757 759
= 715 130
spec 730 1 731
refl 714
law 763
subst 761 25 42 762 764
subst 717 743 718 760 765
subst 717 718 713 742 766
subst 716 714 713 767 764
+ 390 5
= 769 1
+ 51 314
= 771 335
refl 640
law 773
subst 772 25 42 762 774
= 391 340
spec 400 17 401
spec 776 1 777
subst 770 640 713 775 778
= 705 13
= 258 1
= 1 407
= 407 1
= 413 130
refl 651
law 785
subst 784 453 17 455 786
addS 17 0
law 788
subst 783 651 113 787 789
refl 648
law 791
subst 782 648 113 790 792
subst 781 648 628 732 793
refl 114
law 795
subst 780 113 628 794 796
subst 712 639 713 779 797
subst 712 713 714 768 798
subst 706 25 5 711 799
mp 115 704 800
intro 801
mp 703 171 802
intro 803
gen 804
mp 102 171 805
intro 806
dne 807
intro 808
gen 809
gen 810
mp 121 699 811
intro 812
= 187 17
imp 814 89
all 815
imp 816 89
= 356 94
imp 818 89
all 819
imp 820 89
+ 181 8
= 822 17
spec 819 8 171
+ 354 18
= 825 1
= 1 341
refl 95
law 828
subst 827 95 17 171 829
subst 315 17 95 830 322
= 825 13
= 1 181
+ 354 17
= 1 834
refl 341
law 836
subst 835 341 94 171 837
refl 94
law 839
subst 833 94 341 838 840
+ 5 181
+ 1 842
+ 341 1
+ 834 5
= 1 845
= 845 1
+ 842 1
+ 17 354
+ 849 5
= 850 1
+ 5 344
spec 676 1 677
spec 32 181 853
+ 5 187
+ 354 5
+ 17 856
= 857 25
+ 1 354
= 356 859
spec 15 181 171
spec 860 1 861
refl 855
law 863
subst 858 187 344 862 864
+ 849 1
+ 17 356
= 866 867
+ 314 1
= 869 673
all 870
spec 23 5 171
spec 871 181 872
spec 868 1 873
subst 851 855 852 865 874
subst 851 852 843 854 875
= 845 13
spec 860 5 861
refl 844
law 879
subst 877 341 842 878 880
subst 847 848 843 876 881
subst 846 844 843 882 880
+ 181 13
+ 5 17
+ 354 885
= 886 1
+ 1 341
+ 5 834
= 889 8
refl 888
law 891
subst 890 341 842 878 892
v n6
+ 894 8
+ 894 1
+ 5 896
= 895 897
all 898
spec 34 181 171
spec 899 1 900
spec 358 5 901
subst 887 888 843 893 902
= 825 356
refl 822
law 905
subst 904 8 13 635 906
subst 826 884 843 903 907
subst 826 843 844 883 908
subst 832 341 94 841 909
subst 826 95 17 831 910
mp 823 824 911
intro 912
mp 821 171 913
intro 914
gen 915
mp 98 171 916
intro 917
dne 918
mp 817 171 919
intro 920
gen 921
mp 98 171 922
intro 923
dne 924
intro 925
intro 926
gen 927
gen 928
gen 929
mp 112 813 930
intro 931
spec 90 1 171
spec 3 1 171
mp 3 933 934
intro 935
gen 936
mp 93 932 937
intro 938
* 69 130
* 5 130
* 17 941
= 940 942
imp 84 943
all 944
* 59 0
* 1 0
* 5 947
= 946 948
ind 84
* 69 0
= 951 1
= 0 1
* 5 0
* 17 0
= 955 70
= 1 954
mul0 1
law 958
refl 947
law 960
subst 957 947 0 959 961
refl 954
law 963
subst 956 0 947 962 964
= 1 955
mul0 5
law 967
subst 966 954 0 968 964
subst 953 954 948 965 969
mul0 59
law 971
subst 952 0 948 970 972
mp 949 950 973
* 94 17
* 975 6
= 976 1
+ 82 69
* 975 5
+ 979 975
= 980 1
+ 83 69
* 94 69
+ 983 975
= 984 1
+ 59 5
* 17 986
+ 69 17
* 94 988
* 94 1
= 989 990
* 17 6
= 1 992
mulS 5 1
law 994
refl 941
law 996
subst 993 941 986 995 997
refl 987
law 999
subst 991 986 941 998 1000
= 1 989
+ 69 1
* 94 1003
+ 983 990
= 1004 1005
* 181 8
* 181 5
* 181 1
+ 1008 1009
= 1007 1010
all 1011
spec 74 17 171
spec 1012 59 1013
spec 1006 5 1014
subst 1002 987 982 1015 1000
subst 985 987 942 1001 1016
+ 1 975
= 980 1018
refl 978
law 1020
subst 1019 82 83 171 1021
subst 981 982 942 1017 1022
mulS 69 1
law 1024
subst 977 978 942 1023 1025
intro 1026
gen 1027
mp 945 974 1028
gen 1029
gen 1030
mp 87 939 1031
intro 1032
+ 94 17
* 1034 5
= 1035 1
* 1 18
* 5 1034
= 1038 1
* 1 17
+ 1040 64
* 5 94
* 5 17
+ 1042 1043
= 1044 1
+ 70 64
* 94 5
+ 1047 1043
+ 1047 1
= 1048 1049
spec 66 1 171
spec 65 5 1051
refl 1046
law 1053
subst 1050 64 59 1052 1054
+ 1 1043
= 1044 1056
spec 65 17 1051
refl 1041
law 1059
subst 1057 1040 70 1058 1060
subst 1045 1046 77 1055 1061
* 5 95
+ 1042 59
= 1063 1064
spec 74 1 171
spec 73 17 1066
spec 1065 5 1067
subst 1039 1041 77 1062 1068
* 1034 1
* 1 1034
= 1070 1071
spec 66 18 171
spec 1072 1 1073
subst 1036 1037 77 1069 1074
gen 1075
gen 1076
gen 1077
mp 81 1033 1078
intro 1079
* 17 601
* 17 130
+ 69 1082
= 1081 1083
imp 72 1084
all 1085
* 5 218
+ 59 954
= 1087 1088
ind 72
* 17 227
= 1091 1
= 69 1
+ 59 0
+ 69 0
= 1095 1003
refl 1094
law 1097
subst 1096 0 954 969 1098
= 1 1095
add0 59
law 1101
subst 1100 1094 59 1102 1098
subst 1093 1094 1088 1099 1103
= 1091 70
refl 1087
law 1106
subst 1105 218 1 234 1107
subst 1092 59 1088 1104 1108
mp 1089 1090 1109
* 94 615
= 1111 1
* 17 9
s 18
* 94 1114
= 1115 1
+ 68 17
* 94 18
+ 1118 94
= 1119 1
+ 71 17
+ 975 1047
+ 1122 94
= 1123 1
+ 70 17
+ 69 1125
+ 1047 94
+ 975 1127
+ 975 1
= 1128 1129
* 94 6
= 1 1131
mulS 17 1
law 1133
refl 1082
law 1135
subst 1132 1082 1125 1134 1136
refl 1126
law 1138
subst 1130 1125 1082 1137 1139
+ 1122 1
+ 975 1049
= 1141 1142
* 181 94
+ 1144 5
+ 1145 1
+ 1144 8
= 1146 1147
all 1148
spec 23 69 171
spec 1149 70 1150
spec 1143 17 1151
subst 1124 1126 1083 1140 1152
= 1119 329
refl 1117
law 1155
subst 1154 68 71 171 1156
subst 1120 1121 1083 1153 1157
mulS 17 8
law 1159
subst 1116 1117 1083 1158 1160
= 1111 990
addS 5 1
law 1163
refl 1081
law 1165
subst 1162 601 9 1164 1166
subst 1112 1113 1083 1161 1167
intro 1168
gen 1169
mp 1086 1110 1170
gen 1171
gen 1172
mp 75 1080 1173
intro 1174
* 130 5
= 941 1176
imp 65 1177
all 1178
= 947 48
ind 65
= 954 1
* 0 5
= 1 1183
spec 49 1 171
refl 48
law 1186
subst 1184 48 0 1185 1187
subst 1182 0 48 1188 959
mp 1180 1181 1189
= 992 1
= 988 1
+ 64 5
* 6 17
= 1 1194
spec 62 1 171
spec 61 5 1196
refl 1176
law 1198
subst 1195 1176 1193 1197 1199
= 988 42
refl 986
law 1202
subst 1201 59 64 171 1203
subst 1192 1193 1176 1200 1204
subst 1191 986 1176 1205 995
intro 1206
gen 1207
mp 1179 1190 1208
gen 1209
mp 67 1175 1210
intro 1211
* 6 130
+ 941 130
= 1213 1214
imp 61 1215
all 1216
* 130 0
+ 947 0
= 1218 1219
ind 61
* 6 0
= 1222 1
+ 954 0
= 1 1224
add0 947
law 1226
refl 1219
law 1228
subst 1225 1219 947 1227 1229
subst 953 947 1219 1230 962
mul0 130
law 1232
subst 1223 0 1219 1231 1233
mp 1220 1221 1234
* 113 6
= 1236 1
+ 58 6
* 113 5
+ 1239 113
= 1240 1
+ 60 6
+ 69 5
+ 1243 113
= 1244 1
+ 60 5
s 1246
+ 1243 17
s 1248
= 1249 1
+ 986 1
s 1251
+ 988 5
s 1253
= 1254 1
+ 986 130
+ 988 6
= 1257 603
refl 1256
law 1259
subst 1258 986 941 998 1260
= 1 1257
addS 986 1
law 1263
subst 1262 1256 1252 1264 1260
subst 1255 1256 1214 1261 1265
= 1249 130
+ 1243 1
+ 1003 5
= 1268 1269
+ 975 5
+ 1271 1
+ 1129 5
= 1272 1273
all 1274
spec 29 59 171
spec 1275 1 1276
spec 1270 5 1277
refl 1247
law 1279
subst 1267 1246 1251 1278 1280
subst 1250 1252 1214 1266 1281
addS 60 5
law 1283
subst 1245 1247 1214 1282 1284
= 1240 607
refl 1238
law 1287
subst 1286 58 60 171 1288
subst 1241 1242 1214 1285 1289
mulS 6 1
law 1291
subst 1237 1238 1214 1290 1292
intro 1293
gen 1294
mp 1217 1235 1295
gen 1296
mp 63 1212 1297
intro 1298
* 51 130
= 1300 130
imp 56 1301
all 1302
* 51 0
= 1304 0
ind 56
mul0 51
law 1307
mp 1305 1306 1308
* 51 6
= 1310 1
+ 55 51
* 51 5
+ 1313 51
= 1314 1
+ 55 0
s 1316
+ 1313 0
s 1318
= 1319 1
s 55
s 1313
= 1322 130
refl 1321
law 1324
subst 1323 55 1 171 1325
= 1319 130
add0 55
law 1328
refl 1317
law 1330
subst 1327 1316 55 1329 1331
subst 1320 1321 130 1326 1332
addS 55 0
law 1334
subst 1315 1317 130 1333 1335
mulS 51 1
law 1337
subst 1311 1312 130 1336 1338
intro 1339
gen 1340
mp 1303 1309 1341
mp 57 1299 1342
intro 1343
* 5 51
= 1345 1
+ 947 1
+ 954 5
= 1348 1
= 1348 13
refl 1347
law 1351
subst 1350 947 0 959 1352
subst 1349 2 1 934 1353
mulS 1 0
law 1355
subst 1346 1347 1 1354 1356
gen 1357
mp 54 1344 1358
intro 1359
* 0 130
= 1361 0
imp 49 1362
all 1363
* 0 0
= 1365 0
ind 49
mul0 0
law 1368
mp 1366 1367 1369
* 0 6
= 1371 1
+ 48 0
+ 1183 0
= 1374 1
add0 48
law 1376
subst 1375 48 0 171 1377
mulS 0 1
law 1379
subst 1372 1373 0 1378 1380
intro 1381
gen 1382
mp 1364 1370 1383
mp 50 1360 1384
intro 1385
= 95 25
= 94 17
imp 1387 1388
= 187 8
= 181 5
imp 1390 1391
all 1392
spec 40 17 171
spec 1393 5 1394
spec 1389 1 1395
= 314 1
= 719 1
spec 14 5 367
subst 1398 13 8 1399 171
subst 1397 42 8 1400 762
mp 36 1396 1401
intro 1402
gen 1403
gen 1404
gen 1405
mp 47 1386 1406
intro 1407
+ 17 130
= 1409 601
imp 1410 37
imp 38 1411
all 1412
= 227 218
imp 1414 145
ind 38
= 453 1
subst 1417 218 1 234 171
subst 286 227 1 1418 624
intro 1419
mp 1415 1416 1420
= 714 9
inj 25 8
law 1423
+ 94 6
= 1425 1
subst 1426 601 9 1164 171
= 1 1425
addS 17 1
law 1429
refl 1409
law 1431
subst 1428 1409 714 1430 1432
subst 717 1409 9 1427 1433
mp 1422 1424 1434
mp 36 171 1435
intro 1436
intro 1437
gen 1438
mp 1413 1421 1439
gen 1440
gen 1441
mp 41 1408 1442
intro 1443
+ 94 18
= 1445 1
+ 1034 5
= 1447 1
+ 885 1
+ 17 94
+ 1450 1
+ 17 95
= 1451 1452
spec 871 17 872
spec 1453 1 1454
= 1447 13
spec 730 5 731
refl 19
law 1458
subst 1456 18 885 1457 1459
subst 1448 1449 31 1455 1460
= 1 1447
+ 1034 1
+ 94 25
= 1463 1464
= 844 822
all 1466
spec 23 17 171
spec 1467 5 1468
spec 1465 1 1469
subst 1462 19 20 1470 1459
subst 1446 19 31 1461 1471
gen 1472
gen 1473
gen 1474
mp 35 1444 1475
intro 1476
+ 17 13
+ 314 17
= 1 1479
spec 1467 1 1468
spec 870 5 1481
refl 26
law 1483
subst 1480 26 1478 1482 1484
= 1445 95
refl 20
law 1487
subst 1486 8 13 635 1488
subst 1446 1478 26 1485 1489
subst 1448 20 26 1490 1470
gen 1491
gen 1492
gen 1493
mp 30 1477 1494
intro 1495
+ 18 130
+ 17 601
= 1497 1498
imp 21 1499
all 1500
+ 8 0
+ 5 218
= 1502 1503
ind 21
+ 18 0
= 1506 1
= 18 25
= 1 227
refl 218
law 1510
subst 1509 218 1 234 1511
refl 8
law 1513
subst 1508 1 218 1512 1514
add0 8
law 1516
subst 1507 8 1503 1515 1517
mp 1504 1505 1518
+ 1034 6
= 1520 1
s 19
s 1447
= 1523 1
s 20
s 1445
= 1526 1
+ 17 9
+ 94 1114
= 1529 95
= 1 615
subst 1531 601 9 1164 683
refl 1528
law 1533
subst 1530 9 601 1532 1534
= 1 1529
addS 17 8
law 1537
subst 1536 1528 1525 1538 1534
subst 1527 1528 1498 1535 1539
= 1523 130
refl 1522
law 1542
subst 1541 19 20 171 1543
subst 1524 1525 1498 1540 1544
addS 18 1
law 1546
subst 1521 1522 1498 1545 1547
intro 1548
gen 1549
mp 1501 1519 1550
gen 1551
gen 1552
mp 24 1496 1553
intro 1554
+ 130 5
= 601 1556
imp 14 1557
all 1558
= 218 2
ind 14
+ 0 5
= 1 1562
refl 2
law 1564
subst 1563 2 1 934 1565
subst 228 1 2 1566 234
mp 1560 1561 1567
= 1114 1
s 13
+ 6 17
= 1 1571
spec 11 1 171
spec 10 5 1573
refl 1556
law 1575
subst 1572 1556 1570 1574 1576
= 1114 130
refl 9
law 1579
subst 1578 8 13 171 1580
subst 1569 1570 1556 1577 1581
subst 616 9 1556 1582 1164
intro 1583
gen 1584
mp 1559 1568 1585
gen 1586
mp 16 1555 1587
intro 1588
+ 6 130
s 601
= 1590 1591
imp 10 1592
all 1593
+ 130 0
= 1595 372
ind 10
+ 6 0
= 1598 1
subst 568 1 218 1512 590
add0 130
law 1601
subst 1599 130 372 1600 1602
mp 1596 1597 1603
+ 113 6
= 1605 1
s 7
s 617
= 1608 1
s 9
s 1114
= 1611 130
refl 1610
law 1613
subst 1612 9 601 1532 1614
= 1608 130
refl 1607
law 1617
subst 1616 7 9 171 1618
subst 1609 1610 1591 1615 1619
addS 6 1
law 1621
subst 1606 1607 1591 1620 1622
intro 1623
gen 1624
mp 1594 1604 1625
gen 1626
mp 12 1589 1627
intro 1628
+ 0 130
= 1630 130
imp 3 1631
all 1632
+ 0 0
= 1634 0
ind 3
add0 0
law 1637
mp 1635 1636 1638
+ 0 6
= 1640 1
s 2
s 1562
= 1643 130
refl 1642
law 1645
subst 1644 2 1 171 1646
addS 0 1
law 1648
subst 1641 1642 130 1647 1649
intro 1650
gen 1651
mp 1633 1639 1652
mp 4 1629 1653"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0)))))) :=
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
