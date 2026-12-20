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
v n1
+ 4 10
= 3 11
imp 12 6
all 13
imp 14 6
imp 9 15
all 16
all 17"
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
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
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
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
= 22 1
imp 220 83
all 221
imp 222 83
imp 223 83
+ 180 0
= 225 8
imp 226 83
all 227
imp 228 83
imp 229 83
= 10 180
imp 231 83
all 232
imp 233 83
imp 230 234
hyp
spec 176 11 236
spec 235 1 237
+ 20 1
s 239
+ 240 0
= 241 239
imp 242 83
all 243
imp 244 83
+ 8 1
spec 143 246 236
+ 54 21
+ 248 0
= 249 239
imp 250 83
all 251
imp 252 83
= 241 248
imp 254 83
all 255
imp 256 83
+ 96 1
s 258
+ 259 0
+ 54 180
= 260 261
imp 262 83
all 263
imp 264 83
+ 261 0
= 266 8
imp 267 83
all 268
imp 269 83
= 260 8
imp 271 83
all 272
imp 273 83
imp 270 274
imp 265 275
+ 111 1
s 277
+ 278 0
= 279 20
imp 280 83
all 281
imp 282 83
= 279 8
imp 284 83
all 285
imp 286 83
imp 92 287
imp 283 288
all 289
+ 54 11
s 246
spec 109 292 236
spec 290 291 293
spec 276 246 294
+ 292 0
= 296 291
spec 255 0 236
+ 240 8
= 299 0
* 54 8
+ 301 54
+ 55 302
= 0 248
= 248 0
* 1 8
+ 306 54
+ 51 307
+ 301 1
+ 55 309
+ 308 310
+ 307 309
= 312 302
+ 1 54
= 314 54
+ 191 54
* 54 20
+ 317 1
+ 316 318
+ 317 54
= 319 320
+ 51 316
+ 55 318
+ 322 323
+ 55 320
= 324 325
imp 321 326
imp 315 327
* 1 96
+ 329 54
* 54 96
+ 331 1
+ 330 332
= 333 8
+ 51 330
+ 55 332
+ 335 336
+ 55 8
= 337 338
imp 334 339
imp 315 340
all 341
= 314 20
* 1 111
+ 344 54
* 54 111
+ 346 1
+ 345 347
= 348 8
+ 51 345
+ 55 347
+ 350 351
= 352 209
imp 349 353
imp 343 354
all 355
all 356
* 1 199
+ 358 54
+ 359 96
= 360 8
+ 51 359
+ 55 96
+ 362 363
= 364 209
imp 361 365
imp 343 366
all 367
all 368
all 369
+ 51 111
+ 371 363
= 372 209
imp 203 373
imp 343 374
all 375
all 376
all 377
all 378
+ 1 199
= 380 20
+ 371 207
= 382 209
imp 203 383
imp 381 384
all 385
all 386
all 387
all 388
all 389
spec 218 1 236
spec 390 54 391
spec 379 307 392
spec 370 309 393
spec 357 54 394
spec 342 302 395
spec 328 0 396
spec 6 54 236
mp 315 397 398
+ 54 1
= 400 54
+ 51 54
+ 55 1
+ 402 403
+ 55 54
= 404 405
imp 401 406
imp 315 407
= 400 8
= 404 338
imp 409 410
imp 315 411
all 412
= 404 209
imp 409 414
imp 343 415
all 416
all 417
+ 54 96
= 419 8
+ 402 363
= 421 209
imp 420 422
imp 343 423
all 424
all 425
all 426
spec 379 54 392
spec 427 1 428
spec 418 54 429
spec 413 54 430
spec 408 8 431
mp 315 432 398
spec 3 54 236
mp 401 433 434
mp 313 399 435
= 11 310
= 54 308
+ 306 316
= 54 439
= 21 0
+ 439 0
= 248 442
imp 441 443
imp 440 444
= 54 8
= 180 0
= 261 11
imp 447 448
imp 446 449
all 450
+ 54 20
= 452 11
imp 179 453
imp 446 454
all 455
all 456
spec 186 54 236
spec 457 11 458
spec 451 308 459
spec 445 310 460
= 54 0
= 400 0
+ 306 1
+ 51 464
+ 308 465
+ 307 464
= 467 307
+ 1 1
= 469 1
+ 191 1
+ 316 471
= 472 316
+ 51 471
+ 322 474
= 475 322
imp 473 476
imp 470 477
+ 329 1
+ 330 479
= 480 8
+ 51 479
+ 335 482
+ 51 8
= 483 484
imp 481 485
imp 470 486
all 487
= 469 20
+ 344 1
+ 345 490
= 491 8
+ 51 490
+ 350 493
= 494 209
imp 492 495
imp 489 496
all 497
all 498
+ 51 96
+ 362 500
= 501 209
imp 361 502
imp 489 503
all 504
all 505
all 506
+ 371 500
= 508 209
imp 203 509
imp 489 510
all 511
all 512
all 513
all 514
spec 390 1 391
spec 515 307 516
spec 507 464 517
spec 499 1 518
spec 488 307 519
spec 478 0 520
spec 3 1 236
mp 470 521 522
+ 51 1
+ 402 524
= 525 402
imp 401 526
imp 470 527
= 525 484
imp 409 529
imp 470 530
all 531
= 525 209
imp 409 533
imp 489 534
all 535
all 536
+ 402 500
= 538 209
imp 420 539
imp 489 540
all 541
all 542
all 543
spec 515 54 516
spec 544 1 545
spec 537 1 546
spec 532 54 547
spec 528 8 548
mp 470 549 522
mp 401 550 434
mp 468 523 551
= 1 465
= 1 0
= 400 442
imp 554 555
imp 440 556
= 400 11
imp 554 558
imp 446 559
all 560
spec 457 1 458
spec 561 308 562
spec 557 465 563
= 54 307
+ 306 0
= 54 566
imp 462 567
spec 196 0 236
spec 195 54 569
spec 568 307 570
= 54 54
= 54 192
imp 462 573
+ 329 0
= 8 575
imp 88 576
all 577
spec 196 8 236
spec 578 54 579
spec 574 54 580
refl 54
law 582
mp 572 581 583
mp 565 571 584
mp 438 564 585
= 1 464
= 1 566
imp 554 588
spec 195 1 569
spec 589 464 590
= 1 1
= 1 192
imp 554 593
spec 578 1 579
spec 594 1 595
refl 1
law 597
mp 592 596 598
mp 587 591 599
mp 553 586 600
subst 463 466 308 552 601
spec 189 1 236
subst 462 400 308 602 603
mp 438 461 604
+ 51 309
+ 55 464
+ 606 607
+ 309 464
= 609 309
+ 318 471
= 611 318
+ 51 318
+ 55 471
+ 613 614
= 615 323
imp 612 616
imp 315 617
+ 332 479
= 619 8
+ 51 332
+ 55 479
+ 621 622
= 623 338
imp 620 624
imp 315 625
all 626
+ 347 490
= 628 8
+ 51 347
+ 55 490
+ 630 631
= 632 209
imp 629 633
imp 343 634
all 635
all 636
* 54 199
+ 638 1
+ 639 96
= 640 8
+ 51 639
+ 642 363
= 643 209
imp 641 644
imp 343 645
all 646
all 647
all 648
spec 379 309 392
spec 649 464 650
spec 637 54 651
spec 627 309 652
spec 618 0 653
mp 315 654 398
+ 403 524
= 656 403
imp 470 657
imp 401 658
= 469 8
= 656 338
imp 660 661
imp 401 662
all 663
= 400 20
= 656 209
imp 660 666
imp 665 667
all 668
all 669
+ 1 96
= 671 8
+ 403 500
= 673 209
imp 672 674
imp 665 675
all 676
all 677
all 678
+ 55 111
+ 680 500
= 681 209
imp 203 682
imp 665 683
all 684
all 685
all 686
all 687
+ 54 199
= 689 20
+ 680 207
= 691 209
imp 203 692
imp 690 693
all 694
all 695
all 696
all 697
all 698
spec 218 54 236
spec 699 1 700
spec 688 1 701
spec 679 1 702
spec 670 54 703
spec 664 1 704
spec 659 8 705
mp 401 706 434
mp 470 707 522
mp 610 655 708
= 0 607
= 8 606
+ 306 318
= 20 712
+ 712 0
= 21 714
imp 88 715
imp 713 716
= 111 8
= 117 11
imp 179 719
imp 718 720
all 721
all 722
spec 186 8 236
spec 723 0 724
spec 184 606 725
spec 717 607 726
= 0 712
= 712 0
+ 1 8
spec 6 8 236
+ 1 309
+ 1 318
= 733 5
= 318 0
add0 8
law 736
= 318 2
spec 56 8 236
refl 309
law 740
subst 738 301 8 739 741
subst 735 246 8 737 742
refl 732
law 744
subst 734 309 8 743 745
+ 0 318
= 712 747
spec 52 0 236
refl 606
law 750
subst 748 51 1 749 751
subst 729 732 730 746 752
subst 729 730 8 731 753
subst 728 606 8 754 751
mp 711 727 755
+ 301 471
= 0 757
= 757 0
add0 0
law 760
+ 0 464
+ 8 471
= 763 11
= 471 0
add0 1
law 766
= 471 2
spec 52 8 236
refl 464
law 770
subst 768 306 1 769 771
subst 765 469 1 767 772
refl 762
law 774
subst 764 464 1 773 775
+ 0 471
= 757 777
spec 56 0 236
refl 607
law 780
subst 778 55 0 779 781
subst 759 762 2 776 782
subst 759 2 0 761 783
subst 758 607 0 784 781
mp 710 756 785
subst 441 608 310 709 786
mp 437 605 787
subst 305 311 303 436 788
refl 291
law 790
subst 304 291 303 789 791
+ 51 302
+ 793 607
+ 302 464
= 795 302
+ 320 471
= 797 320
+ 51 320
+ 799 614
= 800 325
imp 798 801
imp 315 802
+ 331 54
+ 804 479
= 805 8
+ 51 804
+ 807 622
= 808 338
imp 806 809
imp 315 810
all 811
+ 346 54
+ 813 490
= 814 8
+ 51 813
+ 816 631
= 817 209
imp 815 818
imp 343 819
all 820
all 821
+ 638 54
+ 823 96
= 824 8
+ 51 823
+ 826 363
= 827 209
imp 825 828
imp 343 829
all 830
all 831
all 832
spec 379 302 392
spec 833 464 834
spec 822 54 835
spec 812 302 836
spec 803 0 837
mp 315 838 398
+ 405 524
= 840 405
imp 401 841
imp 401 842
= 840 338
imp 409 844
imp 401 845
all 846
= 840 209
imp 409 848
imp 665 849
all 850
all 851
+ 405 500
= 853 209
imp 420 854
imp 665 855
all 856
all 857
all 858
spec 688 54 701
spec 859 1 860
spec 852 54 861
spec 847 54 862
spec 843 8 863
mp 401 864 434
mp 401 865 434
mp 796 839 866
= 292 793
+ 306 320
= 240 869
+ 869 0
= 299 871
imp 88 872
imp 870 873
= 259 8
+ 259 20
= 876 11
imp 179 877
imp 875 878
all 879
= 278 8
+ 278 20
= 882 11
imp 179 883
imp 881 884
all 885
all 886
spec 186 292 236
spec 887 0 888
spec 880 793 889
spec 874 607 890
= 240 0
+ 54 246
+ 54 239
= 894 0
+ 308 606
+ 322 613
= 897 799
imp 321 898
imp 470 899
+ 335 621
= 901 484
imp 334 902
imp 470 903
all 904
+ 350 630
= 906 209
imp 349 907
imp 489 908
all 909
all 910
spec 507 309 517
spec 911 1 912
spec 905 302 913
spec 900 0 914
mp 470 915 522
mp 313 916 435
= 246 606
= 239 0
= 894 442
imp 919 920
imp 440 921
= 258 0
+ 54 258
= 924 11
imp 923 925
imp 446 926
all 927
spec 457 246 458
spec 928 308 929
spec 922 606 930
mp 438 931 585
+ 606 465
+ 613 474
= 934 613
imp 612 935
imp 470 936
+ 621 482
= 938 484
imp 620 939
imp 470 940
all 941
+ 630 493
= 943 209
imp 629 944
imp 489 945
all 946
all 947
+ 642 500
= 949 209
imp 641 950
imp 489 951
all 952
all 953
all 954
spec 515 309 516
spec 955 464 956
spec 948 1 957
spec 942 309 958
spec 937 0 959
mp 470 960 522
mp 610 961 708
= 239 714
imp 554 963
imp 713 964
= 258 11
imp 554 966
imp 178 967
all 968
spec 723 1 724
spec 969 606 970
spec 965 465 971
mp 711 972 755
mp 553 973 600
subst 919 933 606 962 974
mp 918 932 975
subst 895 896 793 917 976
spec 189 246 236
subst 892 893 793 977 978
mp 868 891 979
mp 710 980 785
subst 300 794 303 867 981
subst 300 303 291 792 982
mp 297 298 983
intro 984
mp 257 295 985
= 188 20
imp 987 83
all 988
imp 989 83
= 188 96
imp 991 83
all 992
imp 993 83
= 266 119
imp 995 83
all 996
imp 997 83
imp 229 998
imp 994 999
= 188 111
imp 1001 83
all 1002
imp 1003 83
+ 452 0
+ 111 8
= 1005 1006
imp 1007 83
all 1008
imp 1009 83
imp 92 1010
imp 1004 1011
all 1012
= 1005 119
imp 1014 83
all 1015
imp 1016 83
imp 92 1017
imp 994 1018
all 1019
all 1020
spec 128 54 236
spec 1021 8 1022
spec 1013 11 1023
spec 1000 1 1024
mp 990 1025 236
mp 223 1026 236
mp 253 986 1027
mp 245 247 1028
intro 1029
mp 224 238 1030
intro 1031
gen 1032
gen 1033
intro 1034
v n7
* 1036 8
+ 1037 199
* 198 8
+ 1039 111
+ 1038 1040
= 1041 0
* 200 0
+ 1043 202
+ 1036 198
* 1045 8
+ 199 111
+ 1046 1047
= 1048 0
+ 70 202
* 96 8
+ 1051 1047
+ 1051 0
= 1052 1053
refl 1050
law 1055
subst 1054 202 8 236 1056
+ 64 1047
= 1048 1058
refl 1044
law 1060
subst 1059 200 20 236 1061
subst 1049 1050 209 1057 1062
* 0 199
* 0 198
+ 96 111
+ 1065 1066
+ 1064 1067
= 0 1048
+ 1064 1065
+ 1070 1066
* 8 198
* 8 1036
+ 1072 1073
+ 1074 0
+ 1073 0
+ 1072 1076
= 1075 1077
* 20 1036
+ 1079 8
+ 1080 0
+ 1079 11
= 1081 1082
all 1083
spec 26 1064 236
spec 1084 1065 1085
spec 1078 1066 1086
+ 1070 202
+ 1074 1047
= 1089 1075
+ 199 0
+ 0 199
= 1091 1092
spec 18 111 236
spec 1093 96 1094
refl 1088
law 1096
subst 1090 202 1066 1095 1097
+ 0 1047
= 1048 1099
= 1046 0
+ 199 198
* 1102 0
+ 198 1036
* 1104 8
= 1105 0
+ 206 204
+ 1039 1037
= 1108 0
+ 1064 204
+ 1072 1037
+ 1072 0
= 1111 1112
* 1036 0
* 0 1036
= 1114 1115
spec 66 198 236
spec 1116 0 1117
refl 1110
law 1119
subst 1113 204 1065 1118 1120
+ 0 1037
= 1108 1122
= 204 1065
spec 66 199 236
spec 1124 0 1125
refl 1107
law 1127
subst 1123 206 1064 1126 1128
subst 1109 1110 1070 1121 1129
* 1104 0
+ 204 1114
= 1131 1132
+ 1036 8
* 1134 0
+ 1114 59
= 1135 1136
all 1137
spec 80 199 236
spec 1138 198 1139
spec 1133 0 1140
subst 1106 1107 1070 1130 1141
= 1046 64
+ 1036 0
+ 0 1036
= 1144 1145
spec 18 198 236
spec 1146 199 1147
refl 1043
law 1149
subst 1143 200 1102 1148 1150
subst 1101 1103 1070 1142 1151
subst 1100 1043 1070 1152 1061
subst 1049 1088 1071 1098 1153
subst 1049 1071 1068 1087 1154
subst 1069 1044 1068 1155 1061
+ 1065 111
+ 1064 96
+ 1157 1158
+ 1073 199
+ 1072 111
+ 1160 1161
= 1162 0
+ 1064 1066
+ 1065 1164
+ 1073 1112
= 1166 1077
v n8
* 20 1168
+ 1169 11
+ 1169 0
+ 8 1171
= 1170 1172
all 1173
spec 37 1065 236
spec 1174 1064 1175
spec 1167 1066 1176
+ 111 1158
+ 1065 1178
+ 199 1161
+ 1073 1180
= 1181 1076
= 1180 0
+ 1064 202
+ 1072 1047
= 1185 1112
refl 1184
law 1187
subst 1186 202 1066 1095 1188
+ 199 1112
+ 1072 1091
= 1190 1191
+ 198 11
+ 198 0
+ 8 1194
= 1193 1195
all 1196
spec 37 111 236
spec 1197 1064 1198
spec 1192 96 1199
subst 1183 1184 1164 1189 1200
refl 1179
law 1202
subst 1182 1178 1164 1201 1203
+ 1160 0
+ 1073 1091
= 1205 1206
+ 1169 8
+ 1208 0
= 1209 1170
all 1210
spec 26 1065 236
spec 1211 111 1212
spec 1207 1158 1213
subst 1163 1179 1165 1204 1214
subst 1163 1165 1068 1177 1215
+ 1157 207
+ 1160 1040
= 1218 1205
+ 0 111
= 1040 1220
refl 207
law 1222
subst 1221 206 1064 1126 1223
refl 1217
law 1225
subst 1219 207 1158 1224 1226
+ 0 1040
= 1041 1228
= 1038 1092
refl 205
law 1231
subst 1230 204 1065 1118 1232
refl 208
law 1234
subst 1229 205 1157 1233 1235
subst 1042 1217 1159 1227 1236
subst 1042 1159 1068 1216 1237
subst 1042 1068 1044 1156 1238
subst 1042 1044 209 1063 1239
intro 1240
intro 1241
gen 1242
gen 1243
gen 1244
gen 1245
gen 1246
gen 1247
gen 1248
mp 219 1035 1249
intro 1250
+ 329 8
= 0 1252
= 1252 0
spec 6 0 236
= 1252 16
spec 52 20 236
refl 192
law 1258
subst 1256 191 1 1257 1259
subst 1254 5 0 1255 1260
subst 1253 192 0 1261 1259
subst 179 0 192 1262 236
intro 1263
gen 1264
gen 1265
gen 1266
mp 197 1251 1267
intro 1268
= 9 0
+ 0 54
spec 18 0 236
spec 17 54 1272
+ 8 54
= 0 1274
= 1274 0
s 2
= 292 147
refl 1277
law 1279
subst 1278 2 0 761 1280
addS 0 1
law 1282
subst 1276 1277 147 1281 1283
refl 1271
law 1285
subst 1275 1271 147 1284 1286
subst 1270 1271 188 1273 1287
gen 1288
mp 190 1269 1289
intro 1290
= 202 0
+ 8 20
+ 20 96
= 1294 28
refl 1293
law 1296
subst 1295 20 0 236 1297
+ 0 96
= 202 1299
refl 180
law 1301
subst 1300 96 8 236 1302
subst 1292 1293 11 1298 1303
intro 1304
intro 1305
gen 1306
gen 1307
gen 1308
gen 1309
mp 187 1291 1310
intro 1311
= 0 8
imp 1313 83
spec 169 0 236
spec 168 8 1315
imp 105 83
= 11 96
imp 1318 83
all 1319
imp 1320 83
imp 1317 1321
spec 160 8 236
spec 1322 0 1323
mp 154 1324 236
mp 158 1316 1325
imp 179 105
spec 94 8 236
spec 1327 0 1328
refl 0
law 1330
subst 1313 0 8 236 1331
mp 88 1329 1332
mp 92 236 1333
intro 1334
mp 1314 1326 1335
intro 1336
gen 1337
gen 1338
mp 177 1312 1339
intro 1340
s 96
+ 1342 0
= 1343 20
imp 1344 83
all 1345
imp 1346 83
spec 152 0 236
mp 146 1348 236
s 111
+ 1350 0
= 1351 96
imp 1352 83
all 1353
imp 1354 83
spec 1353 0 236
+ 1350 8
= 1357 0
= 0 96
= 0 117
refl 119
law 1361
subst 1360 119 20 236 1362
refl 20
law 1364
subst 1359 20 119 1363 1365
= 1357 112
= 0 20
refl 8
law 1369
subst 1368 8 147 236 1370
+ 54 1299
+ 96 147
+ 111 9
= 0 1374
= 1374 0
+ 96 188
+ 54 8
+ 111 1378
= 1379 0
+ 54 97
+ 54 1006
= 1382 188
= 112 1220
spec 18 96 236
spec 1384 0 1385
refl 1381
law 1387
subst 1383 97 1299 1386 1388
+ 111 188
+ 54 112
= 1390 1391
+ 199 11
+ 8 1091
= 1393 1394
all 1395
spec 37 96 236
spec 1396 54 1397
spec 1392 0 1398
subst 1380 1381 1372 1389 1399
= 1374 112
refl 1373
law 1402
subst 1401 147 188 1288 1403
subst 1376 1377 1372 1400 1404
subst 1375 1373 1372 1405 1403
+ 419 0
+ 54 111
+ 1408 8
= 1409 0
+ 1408 0
= 1411 1391
+ 1378 0
= 1413 291
all 1414
spec 26 54 236
spec 1415 96 1416
spec 1412 0 1417
subst 1410 1381 1372 1389 1418
= 1357 16
= 1350 0
+ 96 54
spec 1384 54 1385
+ 111 54
= 0 1424
= 1424 0
= 278 147
add0 96
law 1428
refl 259
law 1430
subst 1427 258 96 1429 1431
addS 96 1
law 1433
subst 1426 259 1342 1432 1434
refl 1422
law 1436
subst 1425 1422 1342 1435 1437
subst 1421 1422 419 1423 1438
refl 1343
law 1440
subst 1420 1342 419 1439 1441
subst 1358 1407 1372 1419 1442
subst 1358 1372 1373 1406 1443
subst 1367 147 8 1371 1444
subst 1358 119 20 1366 1445
mp 1344 1356 1446
intro 1447
mp 1355 236 1448
intro 1449
gen 1450
mp 150 1349 1451
intro 1452
dne 1453
mp 1347 236 1454
intro 1455
= 96 0
= 96 97
subst 1313 0 1 236 1331
= 0 258
add0 20
law 1461
refl 239
law 1463
subst 1460 239 20 1462 1464
subst 1458 1 0 1459 1465
subst 1457 28 8 236 1466
mp 40 236 1467
intro 1468
dne 1469
mp 1347 236 1470
intro 1471
mp 146 1456 1472
intro 1473
dne 1474
mp 1347 236 1475
intro 1476
gen 1477
mp 91 236 1478
intro 1479
dne 1480
intro 1481
intro 1482
gen 1483
gen 1484
mp 170 1341 1485
intro 1486
imp 166 83
= 11 130
imp 1489 83
all 1490
imp 1491 83
imp 1488 1492
all 1493
imp 160 1494
all 1495
imp 86 83
= 11 1
imp 1498 83
all 1499
imp 1500 83
imp 1497 1501
all 1502
ind 160
spec 86 0 236
mp 86 236 1505
intro 1506
dne 1507
intro 1508
gen 1509
mp 1503 1504 1510
= 28 1342
imp 1512 83
all 1513
imp 1514 83
= 11 1350
imp 1516 83
all 1517
imp 1518 83
spec 137 0 236
spec 136 20 1520
= 112 8
imp 1522 83
all 1523
imp 1524 83
imp 1525 83
= 11 111
imp 1527 83
all 1528
imp 1529 83
imp 1526 1530
spec 1531 0 236
= 1351 8
imp 1533 83
all 1534
imp 1535 83
= 1351 9
imp 1537 83
all 1538
imp 1539 83
imp 1525 1540
spec 137 20 236
spec 1541 0 1542
mp 105 1543 236
subst 1536 147 8 1371 1544
mp 1347 236 1545
intro 1546
mp 1317 1532 1547
mp 1321 1521 1548
subst 1519 147 8 1371 1549
mp 1515 236 1550
intro 1551
gen 1552
mp 150 1349 1553
intro 1554
dne 1555
mp 1492 236 1556
intro 1557
= 11 1342
imp 1559 83
all 1560
imp 1561 83
spec 86 9 236
subst 1562 1 0 1459 1563
mp 1492 236 1564
intro 1565
mp 146 1558 1566
intro 1567
dne 1568
intro 1569
gen 1570
intro 1571
gen 1572
mp 1496 1511 1573
mp 161 1487 1574
intro 1575
= 147 1
imp 1577 83
= 9 147
imp 1579 83
all 1580
imp 1581 83
imp 1578 1582
imp 152 1583
all 1584
imp 592 83
= 1 147
imp 1587 83
all 1588
imp 1589 83
imp 1586 1590
ind 152
mp 592 236 598
intro 1593
dne 1594
intro 1595
mp 1591 1592 1596
= 147 147
spec 1580 0 236
refl 147
law 1600
mp 1598 1599 1601
intro 1602
intro 1603
intro 1604
gen 1605
mp 1585 1597 1606
mp 153 1576 1607
intro 1608
nz 0
law 1610
+ 8 147
= 1612 246
+ 0 9
= 1614 2
= 9 1
imp 1615 1616
+ 0 130
= 1618 16
= 130 8
imp 1619 1620
all 1621
spec 49 147 236
spec 1622 1 1623
spec 1617 8 1624
+ 20 9
= 1626 0
+ 130 8
= 1628 0
= 0 239
refl 246
law 1631
subst 1630 246 8 737 1632
subst 1629 8 246 1633 236
+ 54 16
= 0 1628
+ 452 8
= 1637 0
= 248 188
= 28 45
spec 18 8 236
spec 1640 0 1641
subst 1639 11 16 1642 791
+ 54 28
= 1005 1644
spec 1415 8 1416
spec 1645 0 1646
subst 1638 291 1635 1643 1647
= 1628 16
= 130 0
spec 1640 54 1641
+ 20 54
= 0 1652
= 1652 0
= 240 147
refl 292
law 1656
subst 1655 246 8 737 1657
addS 8 1
law 1659
subst 1654 292 9 1658 1660
refl 1274
law 1662
subst 1653 1274 9 1661 1663
subst 1650 1274 1378 1651 1664
refl 10
law 1666
subst 1649 9 1378 1665 1667
subst 1629 1413 1635 1648 1668
subst 1636 10 1635 1669 1667
+ 8 188
+ 20 1378
= 1672 0
+ 20 188
= 1674 1644
+ 96 11
+ 8 97
= 1676 1677
all 1678
spec 37 8 236
spec 1679 54 1680
spec 1675 0 1681
subst 1673 291 1635 1643 1682
= 1626 28
refl 1612
law 1685
subst 1684 147 188 1288 1686
subst 1627 1671 1635 1683 1687
subst 1627 1635 10 1670 1688
subst 1627 10 246 1634 1689
mp 1613 1625 1690
mp 1577 1611 1691
mp 83 236 1692
intro 1693
gen 1694
mp 141 236 1695
intro 1696
dne 1697
intro 1698
gen 1699
mp 144 1609 1700
intro 1701
= 1343 130
imp 1703 83
all 1704
imp 1705 83
spec 1704 0 236
+ 1342 8
= 1708 147
= 0 119
refl 28
law 1711
subst 1710 28 8 236 1712
subst 1368 8 28 1713 1370
= 1708 0
+ 54 45
s 28
s 119
= 0 1718
= 1718 0
+ 45 54
+ 8 96
+ 1722 54
= 1723 0
+ 0 452
= 1671 291
spec 37 0 236
spec 36 54 1727
spec 1726 20 1728
+ 0 1652
+ 8 1422
= 1731 11
= 97 1299
spec 18 20 236
spec 1733 54 1734
refl 1730
law 1736
subst 1732 1652 452 1735 1737
+ 1722 0
= 1739 1677
spec 26 0 236
spec 25 20 1741
spec 1740 54 1742
subst 1724 1730 1725 1738 1743
subst 1724 1725 1716 1729 1744
s 45
= 0 1723
+ 45 1
s 1748
+ 1722 1
s 1750
= 1751 147
add0 45
law 1753
refl 1749
law 1755
subst 1752 1748 45 1754 1756
addS 45 1
law 1758
subst 1724 1749 1746 1757 1759
refl 1721
law 1761
subst 1747 1721 1746 1760 1762
= 1718 147
spec 1733 0 1734
refl 1717
law 1766
subst 1764 28 45 1765 1767
subst 1720 1746 1721 1763 1768
subst 1720 1721 1716 1745 1769
subst 1719 1717 1716 1770 1767
+ 419 8
= 1772 0
+ 54 119
= 1774 188
refl 1644
law 1776
subst 1775 28 45 1765 1777
= 1407 1381
spec 1415 20 1416
spec 1779 0 1780
subst 1773 1644 1716 1778 1781
= 1708 16
= 1342 0
= 0 1422
= 1422 0
= 259 147
refl 240
law 1788
subst 1787 239 20 1462 1789
addS 20 1
law 1791
subst 1786 240 130 1790 1792
refl 1652
law 1794
subst 1785 1652 130 1793 1795
subst 1784 1652 452 1735 1796
refl 131
law 1798
subst 1783 130 452 1797 1799
subst 1715 1005 1716 1782 1800
subst 1715 1716 1717 1771 1801
subst 1709 28 8 1714 1802
mp 132 1707 1803
intro 1804
mp 1706 236 1805
intro 1806
gen 1807
mp 91 236 1808
intro 1809
dne 1810
intro 1811
gen 1812
gen 1813
mp 138 1702 1814
intro 1815
+ 199 96
+ 1817 0
= 1818 117
imp 1819 83
all 1820
imp 1821 83
+ 198 111
+ 1823 0
= 1824 1817
imp 1825 83
all 1826
imp 1827 83
+ 1817 11
= 1829 117
spec 1826 11 236
+ 1823 21
= 1832 1299
+ 199 8
= 0 199
+ 198 20
= 0 1836
refl 1834
law 1838
subst 1837 1834 111 236 1839
refl 111
law 1841
subst 1835 111 1834 1840 1842
+ 1836 0
= 1832 1844
= 0 1006
refl 97
law 1847
subst 1846 97 20 236 1848
subst 1359 20 97 1849 1365
= 1832 0
+ 96 199
+ 8 1852
+ 0 1853
+ 1834 97
+ 1836 1006
= 0 1856
= 1856 0
+ 8 199
+ 1859 1299
+ 20 198
+ 8 111
+ 1861 1862
= 1863 0
+ 0 1852
+ 8 1865
spec 1679 0 1680
spec 35 1852 1867
+ 199 1299
+ 8 1869
+ 198 1862
+ 20 1871
= 1872 28
= 1871 0
+ 0 1817
+ 8 1823
= 1876 11
+ 0 198
= 1194 1878
spec 18 199 236
spec 1879 96 1880
refl 1875
law 1882
subst 1877 1817 1852 1881 1883
+ 1036 11
+ 8 1144
= 1885 1886
all 1887
spec 37 199 236
spec 1888 0 1889
spec 1196 96 1890
subst 1874 1875 1865 1884 1891
refl 1870
law 1893
subst 1873 1869 1865 1892 1894
+ 1861 0
+ 20 1194
= 1896 1897
+ 119 0
= 1899 1676
all 1900
spec 26 8 236
spec 1901 199 1902
spec 1898 1299 1903
subst 1864 1870 1866 1895 1904
subst 1864 1866 1854 1868 1905
+ 1859 97
+ 1861 1006
= 1908 1896
refl 1907
law 1910
subst 1909 97 1299 1386 1911
+ 0 1006
= 1856 1913
spec 1879 8 1880
refl 1855
law 1916
subst 1914 1834 1859 1915 1917
subst 1858 1907 1860 1912 1918
subst 1858 1860 1854 1906 1919
subst 1857 1855 1854 1920 1917
+ 1852 16
+ 111 198
+ 1923 1293
= 1924 0
+ 0 1859
+ 96 1926
+ 8 1861
+ 111 1928
= 1929 0
+ 96 1859
+ 0 1931
+ 111 1861
+ 8 1933
= 1934 11
+ 111 28
+ 20 112
= 1936 1937
spec 1396 8 1397
spec 1938 199 1939
refl 1932
law 1941
subst 1935 1931 1853 1940 1942
+ 111 11
+ 8 112
= 1944 1945
spec 1396 0 1397
spec 1946 1859 1947
subst 1930 1932 1854 1943 1948
+ 199 16
+ 96 1950
+ 198 1293
+ 111 1952
= 1953 112
= 1952 0
+ 0 1834
+ 8 1836
= 1957 11
refl 1956
law 1959
subst 1958 1834 1859 1915 1960
spec 1196 8 1890
subst 1955 1956 1926 1961 1962
refl 1951
law 1964
subst 1954 1950 1926 1963 1965
+ 1923 0
+ 111 1194
= 1967 1968
+ 1834 0
= 1970 1393
all 1971
spec 26 96 236
spec 1972 199 1973
spec 1969 16 1974
subst 1925 1951 1927 1966 1975
subst 1925 1927 1854 1949 1976
+ 1852 11
+ 1923 21
= 1979 1967
refl 1978
law 1981
subst 1980 11 16 1642 1982
+ 0 21
= 1832 1984
refl 1829
law 1986
subst 1985 1817 1852 1881 1987
subst 1851 1978 1922 1983 1988
subst 1851 1922 1854 1977 1989
subst 1851 1854 1855 1921 1990
subst 1845 97 20 1850 1991
subst 1833 1834 111 1843 1992
mp 1830 1831 1993
intro 1994
mp 1828 236 1995
intro 1996
gen 1997
mp 100 236 1998
intro 1999
dne 2000
mp 1822 236 2001
intro 2002
gen 2003
mp 115 236 2004
intro 2005
dne 2006
intro 2007
intro 2008
gen 2009
gen 2010
gen 2011
gen 2012
mp 129 1816 2013
intro 2014
= 112 20
imp 2016 83
all 2017
imp 2018 83
= 1091 96
imp 2020 83
all 2021
imp 2022 83
= 1944 20
spec 2021 11 236
+ 199 21
= 2026 0
= 2026 16
= 0 111
+ 199 20
= 0 2030
refl 1006
law 2032
subst 2031 1006 96 236 2033
refl 96
law 2035
subst 2029 96 1006 2034 2036
+ 0 1862
+ 1006 0
+ 2030 8
= 0 2040
= 2040 0
+ 1862 0
+ 20 199
+ 2044 8
= 2045 0
+ 8 1220
spec 35 111 1867
+ 20 1834
= 2049 28
spec 1093 0 1094
refl 1945
law 2052
subst 2050 112 1220 2051 2053
+ 2044 0
+ 20 1091
= 2055 2056
spec 1901 111 1902
spec 2057 0 2058
subst 2046 1945 2047 2054 2059
subst 2046 2047 2038 2048 2060
= 2040 16
spec 1093 8 1094
refl 2039
law 2064
subst 2062 1006 1862 2063 2065
subst 2042 2043 2038 2061 2066
subst 2041 2039 2038 2067 2065
+ 111 16
+ 199 1293
= 2070 0
+ 8 2030
= 2072 11
refl 1913
law 2074
subst 2073 1006 1862 2063 2075
spec 1197 0 1198
spec 1395 8 2077
subst 2071 1913 2038 2076 2078
= 2026 1091
refl 1944
law 2081
subst 2080 11 16 1642 2082
subst 2027 2069 2038 2079 2083
subst 2027 2038 2039 2068 2084
subst 2028 1006 96 2037 2085
subst 2027 97 20 1850 2086
mp 2024 2025 2087
intro 2088
mp 2023 236 2089
intro 2090
gen 2091
mp 100 236 2092
intro 2093
dne 2094
mp 2019 236 2095
intro 2096
gen 2097
mp 100 236 2098
intro 2099
dne 2100
intro 2101
intro 2102
gen 2103
gen 2104
gen 2105
mp 110 2015 2106
intro 2107
= 246 0
spec 90 1 236
subst 919 8 0 236 737
mp 2109 2110 2111
intro 2112
intro 2113
gen 2114
gen 2115
mp 95 2108 2116
intro 2117
spec 84 0 236
mp 6 2119 1255
intro 2120
gen 2121
mp 87 2118 2122
intro 2123
* 180 8
= 2125 0
* 0 21
* 8 180
= 2128 0
* 0 20
+ 2130 64
* 8 96
* 8 20
+ 2132 2133
= 2134 0
+ 70 64
+ 1051 2133
= 2137 1053
spec 66 0 236
spec 65 8 2139
refl 2136
law 2141
subst 2138 64 59 2140 2142
+ 0 2133
= 2134 2144
spec 65 20 2139
refl 2131
law 2147
subst 2145 2130 70 2146 2148
subst 2135 2136 77 2143 2149
* 8 97
+ 2132 59
= 2151 2152
spec 74 0 236
spec 73 20 2154
spec 2153 8 2155
subst 2129 2131 77 2150 2156
* 180 0
* 0 180
= 2158 2159
spec 66 21 236
spec 2160 0 2161
subst 2126 2127 77 2157 2162
gen 2163
gen 2164
gen 2165
mp 81 2124 2166
intro 2167
* 20 1612
* 20 147
+ 69 2170
= 2169 2171
imp 72 2172
all 2173
* 8 2
* 8 1
+ 59 2176
= 2175 2177
ind 72
* 20 246
= 2180 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2184 2185
* 20 1
= 0 2187
mul0 8
law 2189
refl 2176
law 2191
subst 2188 2176 1 2190 2192
refl 2183
law 2194
subst 2186 1 2176 2193 2195
= 0 2184
add0 59
law 2198
subst 2197 2183 59 2199 2195
subst 2182 2183 2177 2196 2200
= 2180 70
refl 2175
law 2203
subst 2202 2 0 761 2204
subst 2181 59 2177 2201 2205
mp 2178 2179 2206
* 96 1626
= 2208 0
* 20 12
s 21
* 96 2211
= 2212 0
+ 68 20
* 96 21
+ 2215 96
= 2216 0
+ 71 20
* 96 20
+ 2219 1051
+ 2220 96
= 2221 0
+ 70 20
+ 69 2223
+ 1051 96
+ 2219 2225
+ 2219 0
= 2226 2227
* 96 9
= 0 2229
mulS 20 0
law 2231
refl 2170
law 2233
subst 2230 2170 2223 2232 2234
refl 2224
law 2236
subst 2228 2223 2170 2235 2237
+ 2220 0
+ 2219 1053
= 2239 2240
* 111 96
+ 2242 8
+ 2243 0
+ 2242 11
= 2244 2245
all 2246
spec 26 69 236
spec 2247 70 2248
spec 2241 20 2249
subst 2222 2224 2171 2238 2250
= 2216 1299
refl 2214
law 2253
subst 2252 68 71 236 2254
subst 2217 2218 2171 2251 2255
mulS 20 11
law 2257
subst 2213 2214 2171 2256 2258
* 96 0
= 2208 2260
addS 8 0
law 2262
refl 2169
law 2264
subst 2261 1612 12 2263 2265
subst 2209 2210 2171 2259 2266
intro 2267
gen 2268
mp 2174 2207 2269
gen 2270
gen 2271
mp 75 2168 2272
intro 2273
* 8 147
* 147 8
= 2275 2276
imp 65 2277
all 2278
* 0 1
= 2280 51
ind 65
= 2176 0
= 0 306
refl 51
law 2285
subst 2284 51 1 749 2286
mul0 0
law 2288
subst 2283 1 51 2287 2289
mp 2281 2282 2290
* 20 9
= 2292 0
+ 59 8
+ 69 20
= 2295 0
+ 64 8
* 9 20
= 0 2298
spec 62 0 236
spec 61 8 2300
refl 2276
law 2302
subst 2299 2276 2297 2301 2303
= 2295 45
refl 2294
law 2306
subst 2305 59 64 236 2307
subst 2296 2297 2276 2304 2308
mulS 8 0
law 2310
subst 2293 2294 2276 2309 2311
intro 2312
gen 2313
mp 2279 2291 2314
gen 2315
mp 67 2274 2316
intro 2317
* 9 147
+ 2275 147
= 2319 2320
imp 61 2321
all 2322
* 147 1
+ 2280 1
= 2324 2325
ind 61
* 9 1
= 2328 0
+ 2176 1
= 0 2330
add0 2280
law 2332
refl 2325
law 2334
subst 2331 2325 2280 2333 2335
= 0 2176
refl 2280
law 2338
subst 2337 2280 1 2289 2339
subst 554 2280 2325 2336 2340
mul0 147
law 2342
subst 2329 1 2325 2341 2343
mp 2326 2327 2344
* 130 9
= 2346 0
+ 58 9
* 130 8
+ 2349 130
= 2350 0
+ 60 9
+ 69 8
+ 2353 130
= 2354 0
+ 60 8
s 2356
+ 2353 20
s 2358
= 2359 0
+ 2294 0
s 2361
+ 2295 8
s 2363
= 2364 0
+ 2294 147
+ 2295 9
= 2367 1614
= 0 2292
refl 2275
law 2370
subst 2369 2275 2294 2311 2371
refl 2366
law 2373
subst 2368 2294 2275 2372 2374
= 0 2367
addS 2294 0
law 2377
subst 2376 2366 2362 2378 2374
subst 2365 2366 2320 2375 2379
= 2359 147
+ 2353 0
+ 2185 8
= 2382 2383
+ 2219 8
+ 2385 0
+ 2227 8
= 2386 2387
all 2388
spec 32 59 236
spec 2389 0 2390
spec 2384 8 2391
refl 2357
law 2393
subst 2381 2356 2361 2392 2394
subst 2360 2362 2320 2380 2395
addS 60 8
law 2397
subst 2355 2357 2320 2396 2398
= 2350 1618
refl 2348
law 2401
subst 2400 58 60 236 2402
subst 2351 2352 2320 2399 2403
mulS 9 0
law 2405
subst 2347 2348 2320 2404 2406
intro 2407
gen 2408
mp 2323 2345 2409
gen 2410
mp 63 2318 2411
intro 2412
* 54 147
= 2414 147
imp 56 2415
all 2416
* 54 1
= 2418 1
ind 56
mul0 54
law 2421
mp 2419 2420 2422
* 54 9
= 2424 0
= 302 0
s 403
s 309
= 2428 0
s 55
s 301
= 2431 147
refl 2430
law 2433
subst 2432 55 0 236 2434
= 2428 147
add0 55
law 2437
refl 2427
law 2439
subst 2436 403 55 2438 2440
subst 2429 2430 147 2435 2441
addS 55 1
law 2443
subst 2426 2427 147 2442 2444
mulS 54 0
law 2446
subst 2425 405 147 2445 2447
intro 2448
gen 2449
mp 2417 2423 2450
mp 57 2413 2451
intro 2452
* 1 147
= 2454 1
imp 52 2455
all 2456
* 1 1
= 2458 1
ind 52
mul0 1
law 2461
mp 2459 2460 2462
* 1 9
= 2464 0
= 464 0
add0 51
law 2467
subst 2466 51 1 236 2468
mulS 1 0
law 2470
subst 2465 524 1 2469 2471
intro 2472
gen 2473
mp 2457 2463 2474
mp 53 2453 2475
intro 2476
= 97 28
= 96 20
imp 2478 2479
= 112 11
imp 2481 718
all 2482
spec 43 20 236
spec 2483 8 2484
spec 2480 0 2485
= 119 0
= 1722 0
spec 17 8 1272
subst 2488 16 11 2489 236
subst 2487 45 11 2490 1765
mp 39 2486 2491
intro 2492
gen 2493
gen 2494
gen 2495
mp 50 2477 2496
intro 2497
+ 20 147
= 2499 1612
imp 2500 40
imp 41 2501
all 2502
= 246 2
imp 2504 88
ind 41
subst 919 2 0 761 236
subst 179 246 0 2507 1633
intro 2508
mp 2505 2506 2509
= 1717 12
inj 28 11
law 2512
+ 96 9
= 2514 0
subst 2515 1612 12 2263 236
= 0 2514
addS 20 0
law 2518
refl 2499
law 2520
subst 2517 2499 1717 2519 2521
subst 1720 2499 12 2516 2522
mp 2511 2513 2523
mp 39 236 2524
intro 2525
intro 2526
gen 2527
mp 2503 2510 2528
gen 2529
gen 2530
mp 44 2498 2531
intro 2532
+ 96 21
= 2534 0
+ 180 8
= 2536 0
+ 1293 0
+ 1294 0
+ 20 97
= 2539 2540
spec 1901 20 1902
spec 2541 0 2542
= 2536 16
spec 1733 8 1734
refl 22
law 2546
subst 2544 21 1293 2545 2547
subst 2537 2538 34 2543 2548
= 0 2536
+ 96 28
= 225 2551
= 2039 1944
all 2553
spec 26 20 236
spec 2554 8 2555
spec 2552 0 2556
subst 2550 22 23 2557 2547
subst 2535 22 34 2549 2558
gen 2559
gen 2560
gen 2561
mp 38 2533 2562
intro 2563
+ 20 16
+ 119 20
= 0 2566
spec 2554 0 2555
spec 1900 8 2568
refl 29
law 2570
subst 2567 29 2565 2569 2571
= 2534 97
refl 23
law 2574
subst 2573 11 16 1642 2575
subst 2535 2565 29 2572 2576
subst 2537 23 29 2577 2557
gen 2578
gen 2579
gen 2580
mp 33 2564 2581
intro 2582
+ 21 147
+ 20 1612
= 2584 2585
imp 24 2586
all 2587
+ 11 1
+ 8 2
= 2589 2590
ind 24
+ 21 1
= 2593 0
= 21 28
= 0 246
refl 2
law 2597
subst 2596 2 0 761 2598
refl 11
law 2600
subst 2595 0 2 2599 2601
add0 11
law 2603
subst 2594 11 2590 2602 2604
mp 2591 2592 2605
+ 180 9
= 2607 0
s 22
s 2536
= 2610 0
s 23
s 2534
= 2613 0
+ 20 12
+ 96 2211
= 2616 97
= 0 1626
subst 2618 1612 12 2263 1686
refl 2615
law 2620
subst 2617 12 1612 2619 2621
= 0 2616
addS 20 11
law 2624
subst 2623 2615 2612 2625 2621
subst 2614 2615 2585 2622 2626
= 2610 147
refl 2609
law 2629
subst 2628 22 23 236 2630
subst 2611 2612 2585 2627 2631
addS 21 0
law 2633
subst 2608 2609 2585 2632 2634
intro 2635
gen 2636
mp 2588 2606 2637
gen 2638
gen 2639
mp 27 2583 2640
intro 2641
+ 147 8
= 1612 2643
imp 17 2644
all 2645
= 2 5
ind 17
= 0 730
refl 5
law 2650
subst 2649 5 0 1255 2651
subst 2109 0 5 2652 761
mp 2647 2648 2653
= 2211 0
s 16
+ 9 20
= 0 2657
spec 14 0 236
spec 13 8 2659
refl 2643
law 2661
subst 2658 2643 2656 2660 2662
= 2211 147
refl 12
law 2665
subst 2664 11 16 236 2666
subst 2655 2656 2643 2663 2667
subst 1627 12 2643 2668 2263
intro 2669
gen 2670
mp 2646 2654 2671
gen 2672
mp 19 2642 2673
intro 2674
+ 9 147
s 1612
= 2676 2677
imp 13 2678
all 2679
+ 147 1
= 2681 1277
ind 13
+ 9 1
= 2684 0
subst 1579 0 2 2599 1601
add0 147
law 2687
subst 2685 147 1277 2686 2688
mp 2682 2683 2689
+ 130 9
= 2691 0
s 10
s 1628
= 2694 0
s 12
s 2211
= 2697 147
refl 2696
law 2699
subst 2698 12 1612 2619 2700
= 2694 147
refl 2693
law 2703
subst 2702 10 12 236 2704
subst 2695 2696 2677 2701 2705
addS 9 0
law 2707
subst 2692 2693 2677 2706 2708
intro 2709
gen 2710
mp 2680 2690 2711
gen 2712
mp 15 2675 2713
intro 2714
+ 1 147
= 2716 147
imp 6 2717
all 2718
ind 6
mp 470 2720 767
+ 1 9
= 2722 0
s 5
s 730
= 2725 147
refl 2724
law 2727
subst 2726 5 0 236 2728
addS 1 0
law 2730
subst 2723 2724 147 2729 2731
intro 2732
gen 2733
mp 2719 2721 2734
mp 7 2715 2735
intro 2736
gen 761
mp 4 2737 2738"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (n0 + n1)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = (n0 + n1)))))) :=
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
