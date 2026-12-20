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
  peanis_table% "v n3
v n0
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
* 1 14
+ 19 9
= 3 20
imp 21 5
all 22
imp 23 5
imp 24 5
imp 18 25
imp 26 5
s 3
+ 28 1
v n6
= 29 30
imp 31 5
all 32
imp 33 5
s 12
+ 35 1
* 28 0
s 37
= 36 38
imp 39 5
all 40
imp 41 5
v n4
* 1 38
+ 44 12
= 43 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 42 50
imp 51 5
* 12 1
v n7
= 53 54
imp 55 5
all 56
imp 57 5
= 53 0
imp 59 5
all 60
imp 61 5
= 1 10
imp 62 63
imp 58 64
all 65
s 35
+ 67 1
s 28
* 69 0
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 35
= 43 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 66 84
imp 66 5
= 36 71
imp 87 5
all 88
imp 89 5
+ 76 12
= 43 91
imp 92 5
all 93
imp 94 5
imp 95 5
imp 90 96
imp 97 5
imp 86 98
imp 99 5
imp 85 100
imp 101 5
imp 52 102
imp 34 103
all 104
all 105
s 0
+ 107 1
s 43
* 109 12
s 110
= 108 111
imp 112 5
all 113
imp 114 5
* 1 111
+ 116 0
= 3 117
imp 118 5
all 119
imp 120 5
imp 121 5
imp 115 122
imp 123 5
imp 124 5
imp 106 125
imp 126 5
imp 127 5
imp 27 128
imp 129 5
imp 130 5
all 131
imp 132 5
imp 133 5
all 134
imp 135 5
* 54 30
= 29 137
imp 138 5
all 139
imp 140 5
v n8
* 142 54
= 53 143
imp 144 5
all 145
imp 146 5
imp 147 64
all 148
imp 149 84
imp 149 5
imp 151 98
imp 152 5
imp 150 153
imp 154 5
imp 52 155
imp 141 156
all 157
all 158
v n5
* 160 0
s 161
+ 162 1
* 160 43
s 164
* 165 12
s 166
= 163 167
imp 168 5
all 169
imp 170 5
* 1 167
+ 172 161
= 3 173
imp 174 5
all 175
imp 176 5
imp 177 5
imp 171 178
imp 179 5
imp 180 5
imp 159 181
imp 182 5
imp 183 5
imp 27 184
imp 185 5
imp 186 5
all 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 136 192
imp 8 193
all 194
all 195
all 196"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
+ 51 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 0
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 184 0
imp 387 89
all 388
imp 389 89
v n7
= 59 391
imp 392 89
all 393
imp 394 89
= 59 127
imp 396 89
all 397
imp 398 89
= 1 51
imp 399 400
imp 395 401
all 402
s 6
+ 404 1
s 183
* 406 127
s 407
= 405 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 6
= 142 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
imp 403 421
imp 403 89
= 7 408
imp 424 89
all 425
imp 426 89
+ 413 5
= 142 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
imp 423 435
imp 436 89
imp 422 437
imp 438 89
imp 322 439
imp 390 440
all 441
all 442
+ 276 1
= 444 373
imp 445 89
all 446
imp 447 89
+ 378 127
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 448 454
imp 455 89
imp 456 89
imp 443 457
imp 458 89
imp 459 89
imp 386 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 206
all 469
all 470
= 371 6
imp 472 89
all 473
imp 474 89
all 475
= 294 17
imp 477 89
all 478
imp 479 89
imp 480 89
imp 293 481
imp 482 89
imp 483 89
all 484
imp 485 89
all 486
all 487
imp 331 322
all 489
all 490
all 491
all 492
imp 322 89
all 494
imp 495 89
all 496
all 497
all 498
v n6
s 500
= 184 501
imp 502 89
all 503
imp 504 89
v n8
= 59 506
imp 507 89
all 508
imp 509 89
imp 510 401
all 511
imp 512 421
imp 512 89
imp 514 435
imp 515 89
imp 513 516
imp 517 89
imp 322 518
imp 505 519
all 520
all 521
s 253
* 523 5
s 524
= 444 525
imp 526 89
all 527
imp 528 89
* 1 525
+ 530 127
= 17 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 529 536
imp 537 89
imp 538 89
imp 522 539
imp 540 89
imp 541 89
imp 386 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
= 184 391
imp 551 89
all 552
imp 553 89
v n9
= 59 555
imp 556 89
all 557
imp 558 89
imp 559 401
all 560
imp 561 421
imp 561 89
imp 563 435
imp 564 89
imp 562 565
imp 566 89
imp 322 567
imp 554 568
all 569
all 570
* 256 5
s 572
= 444 573
imp 574 89
all 575
imp 576 89
* 1 573
+ 578 127
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 577 584
imp 585 89
imp 586 89
imp 571 587
imp 588 89
imp 589 89
imp 386 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
= 59 255
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 606 400
imp 602 607
all 608
imp 609 209
imp 609 89
imp 611 119
imp 612 89
imp 610 613
imp 614 89
imp 615 89
imp 598 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 550 621
all 622
all 623
all 624
= 254 573
imp 626 89
all 627
imp 628 89
+ 578 142
= 17 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 629 635
imp 636 89
imp 637 89
imp 571 638
imp 639 89
imp 640 89
imp 386 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 598 119
imp 649 650
all 651
all 652
all 653
all 654
= 59 500
imp 656 89
all 657
imp 658 89
imp 659 401
all 660
imp 661 421
imp 661 89
imp 663 435
imp 664 89
imp 662 665
imp 666 89
imp 322 667
imp 390 668
all 669
all 670
imp 386 89
imp 671 672
imp 673 89
imp 674 89
imp 386 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
all 683
= 371 17
imp 685 89
all 686
imp 687 89
= 371 5
imp 689 89
all 690
imp 691 89
= 371 69
imp 693 89
all 694
imp 695 89
imp 692 696
imp 688 697
all 698
all 699
* 127 1
= 701 17
imp 702 89
all 703
imp 704 89
= 701 69
imp 706 89
all 707
imp 708 89
imp 705 709
all 710
all 711
all 712
imp 188 123
all 714
all 715
= 25 69
imp 717 89
all 718
imp 719 89
imp 692 720
all 721
all 722
= 8 127
imp 724 89
all 725
imp 726 89
= 59 17
imp 728 89
all 729
imp 730 89
imp 727 731
imp 692 732
all 733
imp 136 89
imp 734 735
imp 736 89
imp 737 89
imp 692 738
imp 739 89
imp 740 89
all 741
imp 742 89
all 743
all 744
imp 692 212
all 746
* 5 5
* 5 748
s 749
= 58 750
imp 751 89
all 752
imp 753 89
imp 692 754
all 755
* 127 17
* 757 59
* 163 70
= 758 759
all 760
all 761
all 762
all 763
= 371 142
imp 765 89
all 766
imp 767 89
= 8 142
imp 769 89
all 770
imp 771 89
imp 772 602
imp 692 773
all 774
= 25 127
imp 776 89
all 777
imp 778 89
* 183 255
s 780
* 781 5
* 276 255
s 783
* 784 1
s 785
= 782 786
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 249 793
imp 779 794
imp 775 795
imp 768 796
all 797
all 798
all 799
all 800
s 70
* 5 802
+ 803 1
* 17 804
s 805
s 69
* 807 802
= 806 808
all 809
all 810
all 811
imp 219 399
imp 692 813
all 814
= 7 127
imp 816 89
all 817
imp 818 89
* 6 142
s 820
* 821 1
* 338 17
s 823
= 822 824
imp 825 89
all 826
imp 827 89
imp 819 828
all 829
imp 830 89
all 831
imp 832 89
imp 815 833
imp 688 834
all 835
all 836
s 281
+ 757 5
* 838 839
+ 17 840
* 1 839
+ 842 17
* 843 276
+ 844 5
= 841 845
all 846
all 847
all 848
all 849
* 338 1
= 851 5
imp 852 89
all 853
imp 854 89
+ 255 5
= 856 344
imp 857 89
all 858
imp 859 89
imp 860 89
imp 342 861
imp 862 89
imp 855 863
imp 351 864
all 865
all 866
all 867
all 868
all 869
= 371 127
imp 871 89
all 872
imp 873 89
imp 727 606
imp 692 875
all 876
= 5 344
imp 878 89
all 879
imp 880 89
imp 881 89
imp 342 882
imp 883 89
= 184 255
imp 885 89
all 886
imp 887 89
* 183 500
s 889
= 7 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 5
= 391 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
= 127 896
imp 904 89
all 905
imp 906 89
imp 907 89
imp 894 908
imp 909 89
imp 903 910
imp 888 911
all 912
all 913
imp 914 89
imp 884 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 727 920
imp 877 921
imp 874 922
all 923
all 924
all 925
all 926
imp 322 772
all 928
all 929
all 930
all 931
= 143 5
imp 933 89
all 934
imp 935 89
* 183 142
s 937
= 7 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 5
= 127 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 903 951
imp 888 952
all 953
all 954
imp 955 89
all 956
imp 957 89
imp 936 958
imp 734 959
imp 692 960
all 961
all 962
all 963
all 964
s 261
= 444 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
= 184 500
imp 980 89
all 981
imp 982 89
* 183 391
s 984
= 7 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 5
= 506 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
imp 998 322
imp 983 999
all 1000
all 1001
imp 1002 89
imp 979 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
all 1011
all 1012
all 1013
all 1014
* 183 506
s 1016
= 7 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 5
= 555 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 903
imp 888 1031
all 1032
all 1033
= 184 127
imp 1035 89
all 1036
imp 1037 89
= 255 944
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 942 1043
imp 1044 89
imp 1045 903
imp 1038 1046
imp 1034 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
imp 983 519
all 1056
all 1057
imp 979 89
imp 1058 1059
imp 1060 89
imp 1061 89
imp 386 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 606 401
all 1071
imp 1072 89
imp 1073 550
imp 1070 1074
all 1075
all 1076
all 1077
s 276
+ 1079 1
= 1080 525
imp 1081 89
all 1082
imp 1083 89
+ 530 276
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 522 1093
imp 1094 89
imp 1095 89
imp 386 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1072 1104
imp 1070 1105
all 1106
all 1107
all 1108
imp 1070 89
all 1110
imp 1111 89
all 1112
all 1113
s 391
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 568
all 1120
all 1121
s 256
* 1123 5
s 1124
= 444 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 127
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1122 1139
imp 1140 89
imp 1141 89
imp 386 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 6
imp 609 1151
= 1 5
imp 611 1153
imp 1154 89
imp 1152 1155
imp 1156 89
imp 1150 1157
imp 649 1158
all 1159
all 1160
all 1161
all 1162
= 70 5
imp 1164 89
all 1165
imp 1166 89
= 701 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 705 1172
all 1173
all 1174
all 1175
imp 731 400
imp 399 1177
all 1178
imp 606 1177
all 1180
imp 1179 1181
imp 705 1182
all 1183
all 1184
all 1185
imp 231 89
all 1187
imp 1188 89
imp 1189 206
all 1190
imp 731 731
imp 102 1192
all 1193
imp 1194 89
imp 92 1195
imp 1196 89
imp 1197 89
imp 102 1198
imp 1199 89
all 1200
+ 69 1
= 1202 127
imp 1203 89
imp 819 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 692 1212
all 1213
all 1214
= 17 0
= 1 127
imp 1216 1217
+ 701 5
= 1219 142
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 819 1224
imp 1225 89
imp 874 1226
imp 1227 89
imp 1218 1228
imp 1229 89
imp 1206 1230
all 1231
all 1232
all 1233
all 1234
= 5 0
= 1 17
imp 1236 1237
+ 70 5
= 1239 127
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 249 1244
imp 1245 89
imp 688 1246
imp 1247 89
imp 1238 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
all 1253
all 1254
imp 399 731
imp 606 1256
all 1257
imp 1258 89
imp 731 1259
imp 1260 89
imp 1261 89
imp 399 1262
imp 1263 89
imp 606 731
imp 399 1265
all 1266
imp 1267 89
imp 399 1268
imp 1269 89
imp 1270 89
imp 731 1271
imp 1272 89
imp 1264 1273
all 1274
all 1275
all 1276
= 701 18
imp 1278 89
all 1279
imp 1280 89
imp 1281 1171
imp 705 1282
all 1283
all 1284
all 1285
imp 1281 705
imp 1171 1287
all 1288
all 1289
all 1290
+ 17 163
+ 0 701
= 1292 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 1167
all 1301
all 1302
* 255 5
+ 142 1304
* 255 1
+ 127 1306
= 1305 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
+ 127 1304
+ 17 1306
= 1315 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 1305 1316
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1323 1330
imp 1314 1331
all 1332
all 1333
all 1334
all 1335
* 142 5
+ 127 1337
* 142 1
+ 17 1339
= 1338 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
+ 17 1337
+ 127 1339
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1347 1356
all 1357
all 1358
all 1359
= 1339 127
imp 1361 89
all 1362
imp 1363 89
imp 1347 1323
imp 1364 1365
all 1366
all 1367
all 1368
all 1369
imp 1167 1300
all 1371
all 1372
imp 602 731
imp 606 1374
all 1375
imp 1376 89
imp 606 1377
imp 1378 89
imp 1379 89
imp 399 1380
imp 1381 89
imp 399 1374
all 1383
imp 1384 89
imp 606 1385
imp 1386 89
imp 1387 89
imp 731 1388
imp 1389 89
imp 1382 1390
imp 1314 1391
all 1392
all 1393
all 1394
all 1395
imp 1216 1236
= 7 142
imp 1398 89
all 1399
imp 1400 89
+ 757 1
= 1402 142
imp 1403 89
imp 1401 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 874 1409
imp 1410 89
imp 1397 1411
imp 1412 89
imp 1206 1413
all 1414
all 1415
all 1416
all 1417
imp 1236 206
imp 688 1209
imp 1420 89
imp 1419 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
all 1426
all 1427
= 444 255
imp 1429 89
all 1430
imp 1431 89
* 142 127
+ 1433 17
= 1434 255
imp 1435 89
imp 1432 1436
imp 1437 89
= 7 255
imp 1439 89
all 1440
imp 1441 89
+ 1337 1
= 1443 255
imp 1444 89
imp 1442 1445
imp 1446 89
= 127 5
= 17 1
imp 1449 89
imp 1448 1450
imp 1451 89
imp 1447 1452
imp 1438 1453
all 1454
all 1455
all 1456
all 1457
all 1458
all 1459
imp 1230 1206
imp 1413 1461
imp 874 1462
all 1463
all 1464
all 1465
all 1466
imp 1230 1203
imp 1413 1468
all 1469
all 1470
all 1471
all 1472
+ 142 701
= 1292 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1250 1481
all 1482
all 1483
all 1484
= 127 0
= 5 17
imp 1486 1487
= 184 142
imp 1489 89
all 1490
imp 1491 89
+ 1339 17
= 1493 127
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
imp 768 1500
imp 1501 89
imp 1488 1502
imp 1503 89
imp 602 1265
all 1505
imp 1506 89
imp 399 1507
imp 1508 89
imp 1509 89
imp 606 1510
imp 1511 89
imp 1390 1512
imp 1504 1513
all 1514
all 1515
all 1516
all 1517
imp 1264 89
all 1519
imp 1520 89
imp 779 1521
all 1522
all 1523
all 1524
all 1521
all 1526
* 757 1
= 1528 163
imp 1529 89
all 1530
imp 1531 89
imp 1167 1532
all 1533
all 1534
all 1535
imp 1216 89
imp 1532 1167
imp 1537 1538
all 1539
all 1540
all 1541
= 701 255
imp 1543 89
all 1544
imp 1545 89
= 701 142
imp 1547 89
all 1548
imp 1549 89
imp 602 606
imp 659 1551
all 1552
imp 1553 89
imp 1550 1554
imp 1555 89
imp 1556 89
imp 1546 1557
imp 1558 89
* 17 255
= 59 1560
imp 1561 89
all 1562
imp 1563 89
* 17 142
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 127
= 59 1570
imp 1571 89
all 1572
imp 1573 89
imp 1569 1574
imp 1564 1575
imp 1559 1576
all 1577
all 1578
all 1579
all 1580
all 1581
imp 119 1167
all 1583
all 1584
= 55 17
imp 1586 89
all 1587
imp 1588 89
= 59 51
imp 1590 89
all 1591
imp 1592 89
imp 731 1593
imp 399 1594
all 1595
imp 1596 89
imp 97 1597
imp 1598 89
imp 1599 89
imp 1589 1600
imp 1601 89
imp 1179 1602
all 1603
all 1604
imp 731 401
all 1606
= 59 757
imp 1608 89
all 1609
imp 1610 89
imp 1611 399
imp 399 1611
imp 1613 89
imp 1612 1614
imp 1615 89
imp 1607 1616
all 1617
all 1618
all 1619
imp 731 607
all 1621
imp 1611 731
imp 731 1611
imp 1624 89
imp 1623 1625
imp 1626 89
imp 1622 1627
all 1628
all 1629
all 1630
imp 1179 1607
all 1632
all 1633
= 59 1433
imp 1635 89
all 1636
imp 1637 89
imp 1638 1177
all 1639
imp 1179 89
imp 1181 1641
imp 1642 89
imp 1640 1643
imp 1643 1640
imp 1645 89
imp 1644 1646
imp 1647 89
all 1648
all 1649
all 1650
* 555 506
= 59 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 401
all 1657
imp 1658 421
imp 1658 89
imp 1660 435
imp 1661 89
imp 1659 1662
imp 1663 89
imp 322 1664
imp 983 1665
all 1666
all 1667
imp 1668 1059
imp 1669 89
imp 1670 89
imp 386 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1070 1679
all 1680
all 1681
imp 1167 1682
all 1683
all 1684
imp 1171 1281
imp 705 1686
all 1687
all 1688
all 1689
+ 127 17
= 59 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 400
imp 399 1696
all 1697
imp 1698 1179
imp 1179 1698
imp 1700 89
imp 1699 1701
imp 1702 89
all 1703
all 1704
imp 983 440
all 1706
all 1707
imp 1708 1059
imp 1709 89
imp 1710 89
imp 386 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 983 568
all 1720
all 1721
imp 1722 1059
imp 1723 89
imp 1724 89
imp 386 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
+ 506 500
= 184 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 568
all 1739
all 1740
+ 255 127
s 1742
+ 1743 1
+ 500 142
s 1745
* 1746 5
s 1747
= 1744 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 1742
= 17 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
imp 1761 89
imp 1741 1762
imp 1763 89
imp 1764 89
imp 386 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1733 1773
all 1774
all 1775
imp 1719 1776
all 1777
all 1778
* 255 391
= 184 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 519
all 1785
all 1786
* 127 142
s 1788
+ 1789 1
* 127 255
s 1791
* 1792 5
s 1793
= 1790 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 1788
= 17 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
imp 1807 89
imp 1787 1808
imp 1809 89
imp 1810 89
imp 386 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
all 1819
imp 1719 1820
all 1821
all 1822
* 391 500
= 184 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 440
all 1829
all 1830
* 255 127
s 1832
+ 1833 1
* 255 142
s 1835
* 1836 5
s 1837
= 1834 1838
imp 1839 89
all 1840
imp 1841 89
* 1 1838
+ 1843 1832
= 17 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1842 1849
imp 1850 89
imp 1851 89
imp 1831 1852
imp 1853 89
imp 1854 89
imp 386 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
* 506 391
= 184 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 519
all 1869
all 1870
* 500 255
s 1872
* 1873 5
s 1874
= 444 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 127
= 17 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
imp 1888 89
imp 1871 1889
imp 1890 89
imp 1891 89
imp 386 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1868 1665
all 1901
all 1902
imp 1903 1889
imp 1904 89
imp 1905 89
imp 386 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1900 1914
v n10
* 1916 555
= 59 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 401
all 1922
imp 1923 421
imp 1923 89
imp 1925 435
imp 1926 89
imp 1924 1927
imp 1928 89
imp 322 1929
imp 983 1930
all 1931
all 1932
imp 1933 1059
imp 1934 89
imp 1935 89
imp 386 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1733 1944
all 1945
= 1339 5
imp 1947 89
all 1948
imp 1949 89
v n11
* 1951 506
= 59 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 401
all 1957
imp 1958 421
imp 1958 89
imp 1960 435
imp 1961 89
imp 1959 1962
imp 1963 89
imp 322 1964
imp 983 1965
all 1966
all 1967
imp 1968 1059
imp 1969 89
imp 1970 89
imp 386 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1070 1979
all 1980
all 1981
imp 1950 1982
hyp
spec 1684 17 1984
spec 1983 5 1985
mp 705 1986 1984
spec 1946 69 1987
spec 1915 70 1988
imp 554 519
all 1990
all 1991
imp 1992 587
imp 1993 89
imp 1994 89
imp 386 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
* 255 506
= 184 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 568
all 2009
all 2010
* 127 500
s 2012
* 2013 5
s 2014
= 1790 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 1788
= 17 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 89
imp 2011 2029
imp 2030 89
imp 2031 89
imp 386 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
all 2040
imp 2003 2041
spec 1822 5 1984
spec 2042 1 2043
mp 1719 2044 1984
spec 1819 17 2045
mp 1863 1989 2046
intro 2047
intro 2048
gen 2049
gen 2050
gen 2051
intro 2052
* 256 391
= 184 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 519
all 2059
all 2060
+ 338 1
* 784 5
s 2063
= 2062 2064
imp 2065 89
all 2066
imp 2067 89
* 1 2064
+ 2069 337
= 17 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2068 2075
imp 2076 89
imp 2077 89
imp 2061 2078
imp 2079 89
imp 2080 89
imp 386 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 1819 2089
all 2090
* 0 500
= 184 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 440
all 2097
all 2098
* 0 127
s 2100
+ 2101 1
* 0 142
s 2103
* 2104 5
s 2105
= 2102 2106
imp 2107 89
all 2108
imp 2109 89
* 1 2106
+ 2111 2100
= 17 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
imp 2119 89
imp 2099 2120
imp 2121 89
imp 2122 89
imp 386 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
ind 1819
imp 888 519
all 2133
all 2134
+ 2104 1
* 276 5
s 2137
= 2136 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 2103
= 17 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
imp 2151 89
imp 2135 2152
imp 2153 89
imp 2154 89
imp 386 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
* 0 5
* 0 17
= 1 2165
spec 49 5 1984
refl 2164
law 2168
subst 2166 2164 0 2167 2169
imp 390 519
all 2171
all 2172
imp 2173 457
imp 2174 89
imp 2175 89
imp 386 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
= 1 2164
spec 49 1 1984
refl 48
law 2187
subst 2185 48 0 2186 2188
spec 683 5 1984
subst 2184 0 48 2189 2190
subst 2163 0 2164 2170 2191
mp 2131 2132 2192
imp 888 568
all 2194
all 2195
* 253 255
s 2197
+ 2198 1
= 2199 2138
imp 2200 89
all 2201
imp 2202 89
+ 2143 2197
= 17 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2203 2209
imp 2210 89
imp 2211 89
imp 2196 2212
imp 2213 89
imp 2214 89
imp 386 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
* 1 17
+ 17 2224
* 208 17
* 5 127
+ 127 2227
= 2228 1
+ 2224 17
* 6 127
= 1 2231
= 2231 1
* 371 17
+ 51 5
* 2235 127
= 2236 1
+ 1 127
= 128 2238
spec 15 17 1984
spec 2239 2224 2240
* 51 17
+ 2242 2224
* 51 127
+ 2244 2227
+ 1 2227
= 2245 2246
spec 56 17 1984
refl 2243
law 2249
subst 2247 2242 17 2248 2250
* 2235 1
+ 55 59
= 2252 2253
all 2254
spec 80 51 1984
spec 2255 1 2256
spec 2254 17 2257
subst 2237 2243 2225 2251 2258
subst 2237 2225 2230 2241 2259
* 1 127
= 2231 2261
= 6 1
+ 1 51
spec 15 1 1984
spec 14 51 2265
+ 5 51
= 1 2267
= 2267 1
+ 1 0
s 2270
+ 5 0
s 2272
= 2273 208
add0 1
law 2275
refl 2271
law 2277
subst 2274 2270 1 2276 2278
addS 1 0
law 2280
subst 2269 2271 208 2279 2281
refl 2264
law 2283
subst 2268 2264 208 2282 2284
subst 2263 2264 371 2266 2285
refl 2226
law 2287
subst 2262 208 371 2286 2288
subst 2233 2234 2230 2260 2289
subst 2232 2226 2230 2290 2288
subst 2229 2230 2226 2291 2241
* 500 506
+ 506 2293
= 184 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 568
all 2299
all 2300
* 142 500
+ 500 2302
s 2303
* 2304 5
s 2305
= 444 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 127
= 17 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
imp 2319 89
imp 2301 2320
imp 2321 89
imp 2322 89
imp 386 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
+ 5 64
* 208 5
* 5 17
+ 17 2334
= 2335 1
+ 64 5
* 6 17
= 1 2338
= 2338 1
* 371 5
* 2235 17
= 2342 1
= 25 42
spec 15 5 1984
spec 2344 64 2345
+ 372 64
+ 2242 2334
+ 1 2334
= 2348 2349
spec 56 5 1984
refl 2347
law 2352
subst 2350 372 5 2351 2353
spec 2254 5 2257
subst 2343 2347 2332 2354 2355
subst 2343 2332 2337 2346 2356
= 2338 2224
refl 2333
law 2359
subst 2358 208 371 2286 2360
subst 2340 2341 2337 2357 2361
subst 2339 2333 2337 2362 2360
subst 2336 2337 2333 2363 2346
= 184 2293
imp 2365 89
all 2366
imp 2367 89
imp 2368 568
all 2369
all 2370
s 2302
* 2372 5
s 2373
= 444 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 127
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
imp 2387 89
imp 2371 2388
imp 2389 89
imp 2390 89
imp 386 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
= 1744 2306
imp 2400 89
all 2401
imp 2402 89
+ 2311 1742
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 2411 89
imp 2301 2412
imp 2413 89
imp 2414 89
imp 386 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2399 2423
= 59 1916
imp 2425 89
all 2426
imp 2427 89
imp 2428 401
all 2429
imp 2430 421
imp 2430 89
imp 2432 435
imp 2433 89
imp 2431 2434
imp 2435 89
imp 322 2436
imp 983 2437
all 2438
all 2439
imp 2440 1059
imp 2441 89
imp 2442 89
imp 386 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
+ 555 500
= 184 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 2437
all 2457
all 2458
+ 500 127
s 2460
+ 2461 1
+ 391 142
s 2463
* 2464 5
s 2465
= 2462 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 2460
= 17 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
imp 2479 89
imp 2459 2480
imp 2481 89
imp 2482 89
imp 386 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2451 2491
all 2492
imp 1992 638
imp 2494 89
imp 2495 89
imp 386 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
= 184 506
imp 2505 89
all 2506
imp 2507 89
imp 2508 568
all 2509
all 2510
* 501 5
s 2512
= 444 2513
imp 2514 89
all 2515
imp 2516 89
* 1 2513
+ 2518 127
= 17 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2517 2524
imp 2525 89
imp 2526 89
imp 2511 2527
imp 2528 89
imp 2529 89
imp 386 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
= 59 1951
imp 2539 89
all 2540
imp 2541 89
imp 2542 401
all 2543
imp 2544 421
imp 2544 89
imp 2546 435
imp 2547 89
imp 2545 2548
imp 2549 89
imp 322 2550
imp 983 2551
all 2552
all 2553
imp 2554 1059
imp 2555 89
imp 2556 89
imp 386 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
+ 1916 500
= 184 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 2551
all 2571
all 2572
+ 506 142
s 2574
* 2575 5
s 2576
= 1744 2577
imp 2578 89
all 2579
imp 2580 89
* 1 2577
+ 2582 1742
= 17 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2581 2588
imp 2589 89
imp 2590 89
imp 2573 2591
imp 2592 89
imp 2593 89
imp 386 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2565 2602
all 2603
all 2604
imp 2538 2605
spec 1778 17 1984
spec 2606 5 2607
mp 2504 2608 1984
spec 2493 2224 2609
spec 2424 64 2610
mp 1819 2611 1984
subst 2331 2332 2333 2364 2612
subst 2223 2225 2226 2292 2613
intro 2614
gen 2615
mp 2091 2193 2616
intro 2617
gen 2618
gen 2619
mp 1823 2053 2620
intro 2621
imp 505 568
all 2623
all 2624
imp 2625 539
imp 2626 89
imp 2627 89
imp 386 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
+ 506 501
= 184 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 568
all 2642
all 2643
+ 500 253
s 2645
* 2646 5
s 2647
= 1744 2648
imp 2649 89
all 2650
imp 2651 89
* 1 2648
+ 2653 1742
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
imp 2661 89
imp 2644 2662
imp 2663 89
imp 2664 89
imp 386 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2636 2673
all 2674
imp 1775 2675
all 2676
+ 391 0
= 184 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 519
all 2683
all 2684
+ 142 127
s 2686
+ 2687 1
+ 255 0
s 2689
* 2690 5
s 2691
= 2688 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 2686
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 89
imp 2685 2706
imp 2707 89
imp 2708 89
imp 386 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2184 2717
all 2718
ind 1775
+ 506 0
= 184 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 568
all 2726
all 2727
+ 500 0
s 2729
* 2730 5
s 2731
= 1744 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 1742
= 17 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
imp 2745 89
imp 2728 2746
imp 2747 89
imp 2748 89
imp 386 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2173 672
imp 2758 89
imp 2759 89
imp 386 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 390 568
all 2769
all 2770
imp 2771 672
imp 2772 89
imp 2773 89
imp 386 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2771 457
imp 2783 89
imp 2784 89
imp 386 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
= 0 1
imp 2793 2794
imp 2782 2795
imp 390 2437
all 2797
all 2798
= 254 373
imp 2800 89
all 2801
imp 2802 89
+ 378 142
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
imp 2811 89
imp 2799 2812
imp 2813 89
imp 2814 89
imp 386 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2799 457
imp 2824 89
imp 2825 89
imp 386 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 119
imp 2823 2835
all 2836
imp 554 2551
all 2838
all 2839
imp 2840 638
imp 2841 89
imp 2842 89
imp 386 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2840 587
imp 2852 89
imp 2853 89
imp 386 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 119
imp 2851 2863
all 2864
all 2865
spec 654 17 1984
spec 2866 0 2867
spec 2837 0 2868
spec 2796 1 2869
spec 683 17 1984
mp 2768 2870 2871
mp 2184 2872 1984
+ 2690 1
= 2874 2138
imp 2875 89
all 2876
imp 2877 89
+ 2143 2689
= 17 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2878 2884
imp 2885 89
imp 2886 89
imp 2196 2887
imp 2888 89
imp 2889 89
imp 386 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
+ 17 0
+ 127 0
= 1 2900
add0 17
law 2902
refl 2899
law 2904
subst 2901 2899 17 2903 2905
= 1 2899
add0 5
law 2908
refl 2272
law 2910
subst 2907 2272 5 2909 2911
subst 2538 5 2272 2912 1984
subst 2898 17 2899 2906 2913
subst 2757 0 1 2873 2914
intro 2915
gen 2916
mp 2719 2720 2917
imp 554 2437
all 2919
all 2920
imp 2921 587
imp 2922 89
imp 2923 89
imp 386 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2565 89
all 2935
imp 2936 89
spec 1113 127 1984
spec 2937 5 2938
+ 555 1115
= 184 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 2437
all 2945
all 2946
+ 1746 1
+ 391 256
s 2949
* 2950 5
s 2951
= 2948 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 1745
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
imp 2965 89
imp 2947 2966
imp 2967 89
imp 2968 89
imp 386 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
+ 555 391
= 184 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 2437
all 2983
all 2984
+ 391 255
s 2986
* 2987 5
s 2988
= 2462 2989
imp 2990 89
all 2991
imp 2992 89
* 1 2989
+ 2994 2460
= 17 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2993 3000
imp 3001 89
imp 3002 89
imp 2985 3003
imp 3004 89
imp 3005 89
imp 386 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 659 607
all 3015
imp 3016 89
s 506
+ 1916 3018
= 184 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 2551
all 3024
all 3025
+ 391 127
s 3027
+ 3028 1
s 2637
* 3030 5
s 3031
= 3029 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 3027
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 89
imp 3026 3046
imp 3047 89
imp 3048 89
imp 386 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3016 209
imp 3017 119
imp 3059 89
imp 3058 3060
imp 1119 2437
all 3062
all 3063
= 254 1125
imp 3065 89
all 3066
imp 3067 89
+ 1130 142
= 17 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3068 3074
imp 3075 89
imp 3076 89
imp 3064 3077
imp 3078 89
imp 3079 89
imp 386 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 2508 2551
all 3089
all 3090
= 254 2513
imp 3092 89
all 3093
imp 3094 89
+ 2518 142
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 89
imp 3091 3104
imp 3105 89
imp 3106 89
imp 386 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
= 184 3018
imp 3116 89
all 3117
imp 3118 89
imp 3119 2551
all 3120
all 3121
s 501
* 3123 5
s 3124
= 444 3125
imp 3126 89
all 3127
imp 3128 89
* 1 3125
+ 3130 127
= 17 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3129 3136
imp 3137 89
imp 3138 89
imp 3122 3139
imp 3140 89
imp 3141 89
imp 386 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 602 400
imp 395 3151
all 3152
imp 3153 1151
imp 3153 89
imp 3155 1153
imp 3156 89
imp 3154 3157
imp 3158 89
imp 3150 3159
imp 3115 3160
= 184 555
imp 3162 89
all 3163
imp 3164 89
v n12
= 59 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 401
all 3171
imp 3172 421
imp 3172 89
imp 3174 435
imp 3175 89
imp 3173 3176
imp 3177 89
imp 322 3178
imp 3165 3179
all 3180
all 3181
* 1115 5
s 3183
= 254 3184
imp 3185 89
all 3186
imp 3187 89
* 1 3184
+ 3189 142
= 17 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3188 3195
imp 3196 89
imp 3197 89
imp 3182 3198
imp 3199 89
imp 3200 89
imp 386 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
s 555
= 184 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 3179
all 3215
all 3216
s 1115
* 3218 5
s 3219
= 444 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 127
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
imp 3233 89
imp 3217 3234
imp 3235 89
imp 3236 89
imp 386 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 659 400
imp 510 3246
all 3247
imp 3248 1151
imp 3248 89
imp 3250 1153
imp 3251 89
imp 3249 3252
imp 3253 89
imp 3245 3254
imp 3209 3255
all 3256
v n13
= 59 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 401
all 3263
imp 3264 421
imp 3264 89
imp 3266 435
imp 3267 89
imp 3265 3268
imp 3269 89
imp 322 3270
imp 554 3271
all 3272
all 3273
imp 3274 638
imp 3275 89
imp 3276 89
imp 386 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 1119 3271
all 3286
all 3287
imp 3288 1139
imp 3289 89
imp 3290 89
imp 386 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 559 607
all 3300
imp 3301 1151
imp 3301 89
imp 3303 1153
imp 3304 89
imp 3302 3305
imp 3306 89
imp 3299 3307
imp 3285 3308
all 3309
all 3310
spec 1162 142 1984
spec 3311 17 3312
spec 3257 1 3313
spec 3161 5 3314
mp 2932 3315 1984
mp 3088 3316 1984
mp 3059 1984 1984
intro 3318
intro 3319
mp 3061 3317 3320
intro 3321
dne 3322
mp 3017 3323 1984
refl 5
law 3325
subst 1237 5 1 3324 3326
imp 888 2551
all 3328
all 3329
+ 2464 1
= 3331 2138
imp 3332 89
all 3333
imp 3334 89
+ 2143 2463
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3335 3341
imp 3342 89
imp 3343 89
imp 3330 3344
imp 3345 89
imp 3346 89
imp 386 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
s 148
+ 142 183
= 1743 1
+ 17 142
+ 51 3359
+ 255 276
= 1 3361
= 3361 1
+ 51 17
+ 142 3364
+ 51 127
+ 255 3366
= 3367 1
+ 51 148
+ 51 1742
= 3370 371
+ 255 1
+ 1 255
= 3372 3373
spec 15 142 1984
spec 3374 17 3375
refl 3369
law 3377
subst 3371 148 3359 3376 3378
+ 255 371
+ 51 3372
= 3380 3381
+ 500 8
+ 500 1
+ 5 3384
= 3383 3385
all 3386
spec 34 142 1984
spec 3387 51 3388
spec 3382 17 3389
subst 3368 3369 3360 3379 3390
= 3361 3372
= 276 1
+ 17 51
spec 2239 51 2240
+ 127 51
= 1 3396
= 3396 1
s 2899
s 2900
= 3400 208
refl 3399
law 3402
subst 3401 2899 17 2903 3403
addS 17 0
law 3405
subst 3398 3399 183 3404 3406
refl 3394
law 3408
subst 3397 3394 183 3407 3409
subst 3393 3394 3364 3395 3410
refl 3357
law 3412
subst 3392 183 3364 3411 3413
subst 3363 3365 3360 3391 3414
subst 3362 3357 3360 3415 3413
+ 3359 51
+ 127 255
+ 3418 51
= 3419 1
+ 51 142
+ 17 3421
+ 127 371
+ 51 128
= 3423 3424
+ 142 8
+ 5 143
= 3426 3427
all 3428
spec 34 17 1984
spec 3429 51 3430
spec 3425 142 3431
+ 142 51
+ 17 3433
+ 255 51
+ 127 3435
= 3436 128
spec 3374 51 3375
refl 3434
law 3439
subst 3437 3433 3421 3438 3440
+ 3418 1
+ 127 3372
= 3442 3443
+ 142 5
+ 3445 1
= 3446 3426
all 3447
spec 23 17 1984
spec 3448 142 3449
spec 3444 51 3450
subst 3420 3434 3422 3441 3451
subst 3420 3422 3360 3432 3452
s 3359
= 1 3419
+ 3359 0
s 3456
+ 3418 0
s 3458
= 3459 208
add0 3359
law 3461
refl 3457
law 3463
subst 3460 3456 3359 3462 3464
addS 3359 0
law 3466
subst 3420 3457 3454 3465 3467
refl 3417
law 3469
subst 3455 3417 3454 3468 3470
= 1743 208
refl 3356
law 3473
subst 3472 148 3359 3376 3474
subst 3358 3454 3417 3471 3475
subst 3358 3417 3360 3453 3476
subst 3358 3360 3357 3416 3477
+ 1916 506
s 3479
= 184 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 2551
all 3485
all 3486
s 1734
s 3488
* 3489 5
s 3490
= 444 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 127
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3487 3505
imp 3506 89
imp 3507 89
imp 386 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
refl 128
law 3517
= 59 1745
imp 3519 89
all 3520
imp 3521 89
imp 3522 400
imp 659 3523
all 3524
imp 3525 89
= 184 3479
imp 3527 89
all 3528
imp 3529 89
imp 3530 2551
all 3531
all 3532
* 3488 5
s 3534
= 444 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 127
= 17 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
imp 3548 89
imp 3533 3549
imp 3550 89
imp 3551 89
imp 386 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
= 59 2986
imp 3561 89
all 3562
imp 3563 89
imp 3564 400
imp 395 3565
all 3566
imp 3567 89
imp 3568 3516
imp 3560 3569
imp 983 3179
all 3571
all 3572
imp 3573 1059
imp 3574 89
imp 3575 89
imp 386 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 505 3179
all 3585
all 3586
imp 3587 539
imp 3588 89
imp 3589 89
imp 386 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 514 3598
imp 3584 3599
all 3600
spec 1077 142 1984
spec 3601 148 3602
spec 3570 128 3603
mp 3014 3604 1984
imp 3525 3016
imp 3016 3525
imp 3607 89
imp 3606 3608
+ 391 17
= 59 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 400
imp 395 3615
all 3616
imp 395 1177
all 3618
imp 3617 3619
imp 3619 3617
imp 3621 89
imp 3620 3622
imp 3623 89
spec 1704 142 1984
spec 3624 17 3625
mp 3606 1984 1984
intro 3627
intro 3628
mp 3609 3626 3629
intro 3630
dne 3631
mp 3525 3632 1984
mp 3016 1984 3633
intro 3634
mp 3526 3605 3635
subst 3516 128 128 3518 3636
subst 3355 3356 3357 3478 3637
subst 3057 1 5 3327 3638
mp 2977 1984 3639
intro 3640
mp 3058 1984 1984
intro 3642
intro 3643
mp 3061 3317 3644
intro 3645
dne 3646
mp 3016 3647 1984
subst 1237 5 208 3648 3326
+ 391 253
s 3650
+ 3651 1
= 3652 2138
imp 3653 89
all 3654
imp 3655 89
+ 2143 3650
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3656 3662
imp 3663 89
imp 3664 89
imp 3330 3665
imp 3666 89
imp 3667 89
imp 386 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
s 128
+ 127 208
s 3445
= 3679 1
+ 51 2238
+ 142 6
= 1 3682
= 3682 1
+ 142 2235
= 3685 1
+ 51 3445
= 3687 371
+ 1 142
= 143 3689
spec 15 127 1984
spec 3690 1 3691
refl 3424
law 3693
subst 3688 128 2238 3692 3694
+ 142 371
+ 51 143
= 3696 3697
+ 255 8
+ 5 3372
= 3699 3700
all 3701
spec 34 127 1984
spec 3702 51 3703
spec 3698 1 3704
subst 3686 3424 3681 3695 3705
= 3682 143
refl 3678
law 3708
subst 3707 208 371 2286 3709
subst 3684 3423 3681 3706 3710
subst 3683 3678 3681 3711 3709
+ 2238 51
+ 5 142
+ 3714 51
= 3715 1
+ 1 3366
+ 5 371
+ 51 8
= 3718 3719
spec 34 1 1984
spec 33 51 3721
spec 3720 127 3722
+ 1 3396
+ 5 3433
= 3725 8
spec 3690 51 3691
refl 3724
law 3728
subst 3726 3396 3366 3727 3729
+ 3714 1
= 3731 3427
spec 23 1 1984
spec 22 127 3733
spec 3732 51 3734
subst 3716 3724 3717 3730 3735
subst 3716 3717 3681 3723 3736
s 2238
= 1 3715
+ 2238 0
s 3740
+ 3714 0
s 3742
= 3743 208
add0 2238
law 3745
refl 3741
law 3747
subst 3744 3740 2238 3746 3748
addS 2238 0
law 3750
subst 3716 3741 3738 3749 3751
refl 3713
law 3753
subst 3739 3713 3738 3752 3754
= 3679 208
refl 3677
law 3757
subst 3756 128 2238 3692 3758
subst 3680 3738 3713 3755 3759
subst 3680 3713 3681 3737 3760
subst 3680 3681 3678 3712 3761
= 1080 3491
imp 3763 89
all 3764
imp 3765 89
+ 3496 276
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3766 3772
imp 3773 89
imp 3774 89
imp 3487 3775
imp 3776 89
imp 3777 89
imp 386 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3567 3786
imp 3560 3787
imp 3587 1093
imp 3789 89
imp 3790 89
imp 386 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 512 3799
imp 3584 3800
all 3801
spec 1108 142 1984
spec 3802 148 3803
spec 3788 128 3804
mp 3014 3805 1984
mp 3607 1984 1984
intro 3807
intro 3808
mp 3609 3626 3809
intro 3810
dne 3811
mp 3016 3812 1984
mp 3525 3806 3813
subst 3516 3677 3678 3762 3814
subst 3676 3356 3357 3478 3815
subst 3057 208 5 3649 3816
mp 2977 1984 3817
intro 3818
mp 3017 3641 3819
intro 3820
dne 3821
intro 3822
imp 3091 2527
imp 3824 89
imp 3825 89
imp 386 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
= 3029 3535
imp 3835 89
all 3836
imp 3837 89
+ 3540 3027
= 17 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
imp 3846 89
imp 3533 3847
imp 3848 89
imp 3849 89
imp 386 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3834 3858
spec 3859 1 1984
mp 2932 3860 1984
mp 3014 3823 3861
mp 2977 1984 3862
intro 3863
gen 3864
mp 2934 2939 3865
intro 3866
dne 3867
intro 3868
gen 3869
intro 3870
gen 3871
mp 2677 2918 3872
intro 3873
gen 3874
gen 3875
mp 1779 2622 3876
intro 3877
= 59 2686
imp 3879 89
all 3880
imp 3881 89
imp 3882 400
imp 606 3883
spec 3884 1 1984
mp 399 3885 1984
= 70 142
imp 3887 89
all 3888
imp 3889 89
= 70 3445
imp 3891 89
all 3892
imp 3893 89
imp 1167 3894
imp 3890 3895
spec 1689 1 1984
spec 1688 17 3897
spec 3896 5 3898
mp 399 3899 1984
mp 731 3900 1984
mp 1695 3886 3901
intro 3902
intro 3903
gen 3904
intro 3905
mp 1699 1984 3906
spec 1071 1 1984
mp 399 3908 1984
imp 3894 1167
imp 3890 3910
spec 1285 1 1984
spec 1284 17 3912
spec 3911 5 3913
mp 399 3914 1984
mp 1695 3915 1984
mp 731 3909 3916
intro 3917
intro 3918
gen 3919
intro 3920
mp 1700 3907 3921
intro 3922
gen 3923
gen 3924
mp 1705 3878 3925
intro 3926
= 1339 1691
imp 3928 89
all 3929
imp 3930 89
= 1339 17
imp 3932 89
all 3933
= 1306 2686
imp 3935 89
all 3936
imp 3937 89
* 142 8
= 3939 1691
spec 3936 8 1984
* 255 18
= 3942 1
+ 1337 1339
* 255 17
+ 3945 1304
= 3946 1
= 1305 143
refl 1349
law 3949
subst 3948 1339 17 1984 3950
+ 1 1304
= 3946 3952
refl 3944
law 3954
subst 3953 1337 127 1984 3955
subst 3947 1349 1691 3951 3956
* 255 25
+ 3945 1306
= 3958 3959
* 500 8
* 500 5
* 500 1
+ 3962 3963
= 3961 3964
all 3965
spec 74 142 1984
spec 3966 5 3967
spec 3960 1 3968
subst 3943 3944 1691 3957 3969
mp 3940 3941 3970
intro 3971
mp 3938 1984 3972
intro 3973
gen 3974
mp 3934 1984 3975
intro 3976
dne 3977
mp 3931 1984 3978
intro 3979
gen 3980
mp 704 1984 3981
intro 3982
dne 3983
intro 3984
intro 3985
gen 3986
gen 3987
gen 3988
mp 1690 3927 3989
intro 3990
imp 505 1665
all 3992
all 3993
imp 3994 539
imp 3995 89
imp 3996 89
imp 386 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 550 4005
all 4006
imp 1681 4007
all 4008
= 59 1864
imp 4010 89
all 4011
imp 4012 89
imp 4013 401
all 4014
imp 4015 421
imp 4015 89
imp 4017 435
imp 4018 89
imp 4016 4019
imp 4020 89
imp 322 4021
imp 390 4022
all 4023
all 4024
imp 4025 457
imp 4026 89
imp 4027 89
imp 386 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 468 4036
all 4037
ind 1681
imp 390 1665
all 4040
all 4041
imp 4042 457
imp 4043 89
imp 4044 89
imp 386 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 443 672
imp 4054 89
imp 4055 89
imp 386 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 2184 2794
imp 2768 4065
imp 2771 2812
imp 4067 89
imp 4068 89
imp 386 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 2793 119
imp 4077 4078
all 4079
imp 2921 638
imp 4081 89
imp 4082 89
imp 386 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 2932 119
imp 4091 4092
all 4093
all 4094
spec 654 5 1984
spec 4095 0 4096
spec 4080 0 4097
spec 4066 1 4098
mp 4064 4099 2190
mp 468 4100 1984
spec 683 69 1984
subst 4053 0 1 4101 4102
intro 4103
gen 4104
mp 4038 4039 4105
imp 598 89
all 4107
imp 2451 89
all 4109
imp 4110 89
spec 1113 17 1984
spec 4111 5 4112
imp 1119 1930
all 4114
all 4115
imp 4116 3077
imp 4117 89
imp 4118 89
imp 386 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 554 1930
all 4128
all 4129
imp 4130 587
imp 4131 89
imp 4132 89
imp 386 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
* 1951 1916
= 59 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 401
all 4147
imp 4148 421
imp 4148 89
imp 4150 435
imp 4151 89
imp 4149 4152
imp 4153 89
imp 322 4154
imp 3119 4155
all 4156
all 4157
imp 4158 3139
imp 4159 89
imp 4160 89
imp 386 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 1122 3077
imp 4170 89
imp 4171 89
imp 386 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 2508 2437
all 4181
all 4182
imp 4183 3104
imp 4184 89
imp 4185 89
imp 386 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 3119 2437
all 4195
all 4196
imp 4197 3139
imp 4198 89
imp 4199 89
imp 386 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 659 3151
all 4209
imp 4210 1151
imp 4210 89
imp 4212 1153
imp 4213 89
imp 4211 4214
imp 4215 89
imp 4208 4216
imp 4194 4217
imp 3165 2551
all 4219
all 4220
imp 4221 3198
imp 4222 89
imp 4223 89
imp 386 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 3214 2551
all 4233
all 4234
imp 4235 3234
imp 4236 89
imp 4237 89
imp 386 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 395 3246
all 4247
imp 4248 1151
imp 4248 89
imp 4250 1153
imp 4251 89
imp 4249 4252
imp 4253 89
imp 4246 4254
imp 4232 4255
all 4256
imp 554 3179
all 4258
all 4259
imp 4260 638
imp 4261 89
imp 4262 89
imp 386 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 1119 3179
all 4272
all 4273
imp 4274 1139
imp 4275 89
imp 4276 89
imp 386 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 510 607
all 4286
imp 4287 1151
imp 4287 89
imp 4289 1153
imp 4290 89
imp 4288 4291
imp 4292 89
imp 4285 4293
imp 4271 4294
all 4295
all 4296
spec 1162 127 1984
spec 4297 17 4298
spec 4257 1 4299
spec 4218 5 4300
mp 598 4301 1984
mp 4180 4302 1984
mp 612 1984 1984
intro 4304
intro 4305
mp 614 4303 4306
intro 4307
dne 4308
mp 611 4309 1984
subst 1237 5 1 4310 3326
= 59 1872
imp 4312 89
all 4313
imp 4314 89
imp 4315 607
all 4316
imp 4317 89
imp 2508 4155
all 4319
all 4320
imp 4321 2527
imp 4322 89
imp 4323 89
imp 386 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
= 59 1824
imp 4333 89
all 4334
imp 4335 89
imp 4336 3151
all 4337
imp 4338 89
imp 4339 4169
imp 4332 4340
* 3166 1951
= 59 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 401
all 4347
imp 4348 421
imp 4348 89
imp 4350 435
imp 4351 89
imp 4349 4352
imp 4353 89
imp 322 4354
imp 983 4355
all 4356
all 4357
imp 4358 1059
imp 4359 89
imp 4360 89
imp 386 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 505 4355
all 4370
all 4371
imp 4372 539
imp 4373 89
imp 4374 89
imp 386 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4017 4383
imp 4369 4384
all 4385
spec 1077 1433 1984
spec 4386 17 4387
spec 4341 1 4388
mp 4141 4389 1984
= 1339 1835
imp 4391 89
all 4392
imp 4393 89
= 1306 1872
imp 4395 89
all 4396
imp 4397 89
imp 4336 1177
all 4399
imp 659 1177
all 4401
imp 4400 4402
imp 4398 4403
= 3963 17
imp 4405 89
all 4406
imp 4407 89
imp 1179 3619
imp 4408 4409
all 4410
spec 1185 127 1984
spec 4411 1433 4412
spec 4404 17 4413
= 1788 1433
spec 4392 142 1984
= 1 1835
* 1 255
= 1306 4418
spec 66 142 1984
spec 4419 127 4420
refl 1433
law 4422
subst 4417 1433 1788 4421 4423
mp 4415 4416 4424
intro 4425
mp 4394 4414 4426
mp 4317 4427 1984
mp 609 1984 4428
intro 4429
mp 4318 4390 4430
subst 4169 1 5 4311 4431
mp 4127 1984 4432
intro 4433
mp 610 1984 1984
intro 4435
intro 4436
mp 614 4303 4437
intro 4438
dne 4439
mp 609 4440 1984
subst 1237 5 208 4441 3326
= 1080 3125
imp 4443 89
all 4444
imp 4445 89
+ 3130 276
= 17 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4446 4452
imp 4453 89
imp 4454 89
imp 4158 4455
imp 4456 89
imp 4457 89
imp 386 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4338 4466
imp 4332 4467
imp 4372 1093
imp 4469 89
imp 4470 89
imp 386 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4015 4479
imp 4369 4480
all 4481
spec 1108 1433 1984
spec 4482 17 4483
spec 4468 1 4484
mp 4141 4485 1984
imp 3016 611
imp 4487 89
imp 4317 4488
imp 4488 4317
imp 4490 89
imp 4489 4491
imp 4402 89
imp 3619 4493
imp 4494 89
imp 4400 4495
imp 4495 4400
imp 4497 89
imp 4496 4498
imp 4499 89
* 506 127
= 59 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 1177
all 4506
imp 510 1177
all 4508
imp 4509 1641
imp 4510 89
imp 4507 4511
imp 4511 4507
imp 4513 89
imp 4512 4514
imp 4515 89
all 4516
spec 1650 142 1984
spec 4517 127 4518
spec 4500 17 4519
mp 4490 1984 1984
intro 4521
intro 4522
mp 4492 4520 4523
intro 4524
dne 4525
= 1306 142
imp 4527 89
all 4528
imp 4529 89
= 3963 255
imp 4531 89
all 4532
imp 4533 89
imp 4402 3619
imp 4534 4535
* 391 1
= 4537 17
imp 4538 89
all 4539
imp 4540 89
imp 1179 4509
imp 4541 4542
all 4543
spec 1185 142 1984
spec 4544 127 4545
spec 4536 17 4546
mp 4530 4547 1984
mp 609 4548 1984
mp 3016 1984 4549
mp 609 4550 1984
intro 4551
mp 4488 4526 4552
mp 4317 4486 4553
subst 4169 208 5 4442 4554
mp 4127 1984 4555
intro 4556
mp 611 4434 4557
intro 4558
dne 4559
intro 4560
imp 4183 2527
imp 4562 89
imp 4563 89
imp 386 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 4332
spec 4573 1 1984
mp 598 4574 1984
mp 4141 4561 4575
mp 4127 1984 4576
intro 4577
gen 4578
mp 4108 4113 4579
intro 4580
dne 4581
intro 4582
gen 4583
intro 4584
gen 4585
mp 4009 4106 4586
intro 4587
gen 4588
gen 4589
mp 1685 3991 4590
intro 4591
= 701 757
imp 4593 89
all 4594
imp 4595 89
= 1339 1433
imp 4597 89
all 4598
imp 4599 89
= 59 1835
imp 4601 89
all 4602
imp 4603 89
imp 4604 1177
all 4605
imp 602 1177
all 4607
imp 4606 4608
imp 4600 4609
= 1306 17
imp 4611 89
all 4612
imp 4613 89
imp 1179 4402
imp 4614 4615
all 4616
spec 1185 17 1984
spec 4617 69 4618
spec 4610 1 4619
= 69 69
spec 4594 5 1984
refl 69
law 4623
mp 4621 4622 4624
intro 4625
mp 4596 4620 4626
mp 1640 4627 1984
mp 1181 1984 4628
= 70 757
imp 4630 89
all 4631
imp 4632 89
= 701 1433
imp 4634 89
all 4635
imp 4636 89
imp 4606 1181
imp 4637 4638
imp 3934 89
imp 1179 4608
imp 4640 4641
all 4642
spec 1185 5 1984
spec 4643 69 4644
spec 4639 1 4645
= 2334 69
spec 4631 17 1984
= 1 757
= 701 2261
spec 66 17 1984
spec 4650 5 4651
subst 4649 69 2334 4652 4624
mp 4647 4648 4653
intro 4654
mp 4633 4646 4655
mp 1640 4656 1984
mp 1179 4629 4657
intro 4658
intro 4659
mp 1644 1984 4660
imp 1638 399
imp 399 1638
imp 4663 89
imp 4662 4664
imp 731 3151
all 4666
imp 731 3246
all 4668
imp 4604 606
imp 606 4604
imp 4671 89
imp 4670 4672
imp 4673 89
imp 4669 4674
imp 395 400
imp 731 4676
all 4677
* 500 17
= 59 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 731
imp 731 4683
imp 4685 89
imp 4684 4686
imp 4687 89
imp 4678 4688
all 4689
spec 1630 127 1984
spec 4690 17 4691
spec 4675 1 4692
imp 399 3151
all 4694
= 70 127
imp 4696 89
all 4697
imp 4698 89
imp 1181 1179
imp 4699 4700
spec 1185 1 1984
spec 1184 5 4702
spec 4701 127 4703
mp 731 4704 1984
imp 602 401
all 4706
imp 4402 4669
spec 1633 127 1984
spec 4708 5 4709
mp 4707 4710 1984
mp 4695 4705 4711
mp 4667 4693 4712
mp 4662 1984 1984
intro 4714
intro 4715
mp 4665 4713 4716
intro 4717
dne 4718
mp 1638 4719 1984
mp 399 3908 4720
mp 731 4721 1984
intro 4722
intro 4723
gen 4724
intro 4725
mp 1179 1984 1984
intro 4727
intro 4728
mp 1642 1984 4729
intro 4730
dne 4731
mp 1179 4726 4732
intro 4733
mp 1181 1984 1984
intro 4735
intro 4736
mp 1642 1984 4737
intro 4738
dne 4739
mp 1181 4734 4740
intro 4741
mp 1643 4742 1984
intro 4743
mp 1645 4661 4744
intro 4745
gen 4746
gen 4747
gen 4748
mp 1651 4592 4749
intro 4750
mp 731 3909 1984
intro 4752
intro 4753
gen 4754
intro 4755
gen 4756
gen 4757
mp 1634 4751 4758
intro 4759
imp 1574 731
imp 731 1574
imp 4762 89
imp 4761 4763
= 59 1788
imp 4765 89
all 4766
imp 4767 89
imp 4768 399
imp 399 4768
imp 4770 89
imp 4769 4771
imp 4772 89
imp 4667 4773
= 59 161
imp 4775 89
all 4776
imp 4777 89
imp 4778 606
imp 606 4778
imp 4780 89
imp 4779 4781
imp 4782 89
imp 1607 4783
all 4784
spec 1619 5 1984
spec 4785 17 4786
spec 4774 1 4787
mp 1622 4788 1984
mp 4761 1984 1984
intro 4790
intro 4791
mp 4764 4789 4792
intro 4793
dne 4794
subst 1167 69 2334 4652 1984
mp 1574 4795 4796
intro 4797
mp 1623 1984 4798
= 70 163
imp 4800 89
all 4801
imp 4802 89
imp 4699 4803
spec 712 1 1984
spec 711 5 4805
spec 4804 17 4806
mp 731 4807 1984
subst 1167 2334 69 4653 4808
intro 4809
mp 1624 4799 4810
intro 4811
intro 4812
gen 4813
gen 4814
gen 4815
mp 1631 4760 4816
intro 4817
* 17 51
spec 53 17 1984
= 59 163
imp 4821 89
all 4822
imp 4823 89
imp 399 1593
imp 731 4825
all 4826
imp 4827 89
imp 1589 4828
imp 4829 89
imp 4830 89
imp 97 4831
imp 4832 89
= 55 127
imp 4834 89
all 4835
imp 4836 89
imp 606 1593
imp 399 4838
all 4839
imp 4840 89
imp 4837 4841
imp 4842 89
imp 4843 89
imp 1589 4844
imp 4845 89
* 142 51
= 59 4847
imp 4848 89
all 4849
imp 4850 89
imp 1638 4851
imp 4778 4852
imp 4846 4853
= 55 142
imp 4855 89
all 4856
imp 4857 89
imp 602 1593
imp 606 4859
all 4860
imp 4861 89
imp 4858 4862
imp 4863 89
imp 4864 89
imp 4837 4865
imp 4866 89
= 59 4819
imp 4868 89
all 4869
imp 4870 89
imp 1569 4871
imp 1574 4872
imp 4867 4873
all 4874
imp 659 606
imp 602 4876
all 4877
imp 4878 89
imp 1546 4879
imp 4880 89
imp 4881 89
imp 1550 4882
imp 4883 89
imp 1564 1574
imp 1569 4885
imp 4884 4886
all 4887
all 4888
spec 1581 1 1984
spec 1580 5 4890
spec 4889 51 4891
spec 4875 17 4892
spec 4854 1 4893
spec 1604 1 1984
spec 1603 5 4895
mp 1607 4896 1984
mp 4833 4894 4897
= 2224 70
spec 4822 17 1984
= 1 163
spec 4650 1 4651
refl 70
law 4903
subst 4901 70 2224 4902 4904
mp 4899 4900 4905
intro 4906
mp 4824 4898 4907
mp 1611 4908 1984
subst 1167 4819 17 4820 4909
intro 4910
mp 1612 1984 4911
= 70 1337
imp 4913 89
all 4914
imp 4915 89
imp 3890 4916
spec 711 17 4805
spec 4917 5 4918
mp 399 4919 1984
intro 4920
mp 1613 4912 4921
intro 4922
intro 4923
gen 4924
gen 4925
gen 4926
mp 1620 4818 4927
intro 4928
spec 97 5 1984
mp 1589 1984 4930
spec 97 1 1984
mp 97 1984 4932
spec 1584 1 1984
spec 1583 51 4934
mp 400 4935 4752
intro 4936
intro 4937
gen 4938
mp 1596 4933 4939
intro 4940
mp 1599 4931 4941
intro 4942
intro 4943
gen 4944
gen 4945
mp 1605 4929 4946
intro 4947
spec 92 5 1984
subst 1171 5 1 1984 4949
intro 4950
gen 4951
gen 4952
mp 1585 4948 4953
intro 4954
imp 1236 89
= 59 2012
imp 4957 89
all 4958
imp 4959 89
= 59 1791
imp 4961 89
all 4962
imp 4963 89
* 142 391
= 59 4965
imp 4966 89
all 4967
imp 4968 89
= 59 2302
imp 4970 89
all 4971
imp 4972 89
imp 4973 731
imp 4969 4974
all 4975
imp 4976 89
imp 4964 4977
imp 4978 89
imp 4979 89
imp 4960 4980
imp 4981 89
imp 4982 89
all 4983
= 59 2004
imp 4985 89
all 4986
imp 4987 89
imp 4988 1256
all 4989
imp 4990 89
imp 731 4991
imp 4992 89
imp 4993 89
imp 4969 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
* 5 142
spec 1526 5000 1984
spec 4999 2227 5001
= 70 1788
imp 5003 89
all 5004
imp 5005 89
= 701 1791
imp 5007 89
all 5008
imp 5009 89
= 701 2012
imp 5011 89
all 5012
imp 5013 89
mp 4979 1984 1984
intro 5015
intro 5016
mp 4981 1984 5017
intro 5018
dne 5019
mp 4976 1984 1984
intro 5021
intro 5022
mp 4978 5020 5023
intro 5024
dne 5025
spec 4975 17 5026
= 1560 1560
spec 5012 255 1984
refl 1560
law 5030
mp 5028 5029 5031
intro 5032
mp 5014 5027 5033
= 1565 1565
spec 5008 142 1984
refl 1565
law 5037
mp 5035 5036 5038
intro 5039
mp 5010 5034 5040
* 142 255
= 701 5042
imp 5043 89
all 5044
imp 5045 89
= 70 5042
imp 5047 89
all 5048
imp 5049 89
imp 1171 1950
imp 1364 5051
= 1306 5
imp 5053 89
all 5054
imp 5055 89
imp 1167 5056
imp 4614 5057
all 5058
spec 1175 17 1984
spec 5059 5 5060
spec 5052 1788 5061
= 701 2302
imp 5063 89
all 5064
imp 5065 89
= 701 4965
imp 5067 89
all 5068
imp 5069 89
= 59 1780
imp 5071 89
all 5072
imp 5073 89
imp 5074 399
imp 4988 5075
= 70 2302
imp 5077 89
all 5078
imp 5079 89
all 5076
imp 5081 89
imp 5080 5082
= 70 4965
imp 5084 89
all 5085
imp 5086 89
imp 5083 89
imp 5088 89
imp 5087 5089
mp 5088 1984 1984
intro 5091
intro 5092
mp 5090 1984 5093
intro 5094
dne 5095
mp 5081 1984 1984
intro 5097
intro 5098
mp 5083 5096 5099
intro 5100
dne 5101
spec 5076 17 5102
mp 5070 5103 1984
mp 5066 5104 1984
mp 705 5062 5105
* 255 500
= 59 5107
imp 5108 89
all 5109
imp 5110 89
* 3945 1
= 5112 1304
imp 5113 89
all 5114
imp 5115 89
imp 1167 5116
* 4679 1
= 5118 3962
imp 5119 89
all 5120
imp 5121 89
imp 1167 5122
all 5123
spec 1535 127 1984
spec 5124 1 5125
spec 5117 142 5126
imp 395 659
imp 510 5128
= 1306 500
imp 5130 89
all 5131
imp 5132 89
all 5129
imp 5134 89
imp 5133 5135
= 1306 391
imp 5137 89
all 5138
imp 5139 89
imp 5136 89
imp 5141 89
imp 5140 5142
mp 5141 1984 1984
intro 5144
intro 5145
mp 5143 1984 5146
intro 5147
dne 5148
mp 5134 1984 1984
intro 5150
intro 5151
mp 5136 5149 5152
intro 5153
dne 5154
spec 5129 1 5155
* 1337 1
= 5157 4965
imp 5158 89
all 5159
imp 5160 89
imp 1486 89
= 142 0
imp 5163 89
imp 5116 1167
imp 5164 5165
= 255 0
imp 5167 89
imp 5122 1167
imp 5168 5169
all 5170
spec 1541 127 1984
spec 5171 1 5172
spec 5166 500 5173
mp 5162 5174 1984
= 1 1337
refl 701
law 5177
subst 5176 701 5 1984 5178
mp 5087 1984 1984
intro 5180
intro 5181
mp 5090 1984 5182
intro 5183
dne 5184
subst 4988 5 701 5179 5185
mp 5161 5175 5186
mp 395 5156 5187
= 5157 2302
imp 5189 89
all 5190
imp 5191 89
spec 5166 255 5173
mp 5162 5193 1984
mp 5080 1984 1984
intro 5195
intro 5196
mp 5083 5096 5197
intro 5198
dne 5199
subst 5074 5 701 5179 5200
mp 5192 5194 5201
mp 659 5188 5202
mp 602 5127 5203
subst 5111 701 5 1984 5204
mp 5050 5106 5205
mp 5046 1984 5206
intro 5207
gen 5208
mp 1170 5041 5209
intro 5210
dne 5211
mp 5006 1984 5212
intro 5213
gen 5214
mp 4984 5002 5215
intro 5216
dne 5217
mp 1574 1984 5218
intro 5219
= 1 1570
= 2261 0
subst 1237 5 0 1984 3326
spec 49 17 1984
subst 5222 0 5 5223 5224
refl 2334
law 5226
subst 5221 2334 0 5225 5227
spec 102 1 1984
subst 1167 0 2334 5228 5229
mp 1574 1984 5230
intro 5231
mp 4956 5220 5232
intro 5233
dne 5234
intro 5235
intro 5236
intro 5237
gen 5238
gen 5239
gen 5240
gen 5241
gen 5242
mp 1582 4955 5243
intro 5244
spec 703 1 1984
= 142 208
imp 5247 89
all 5248
spec 213 127 1984
mp 5162 5250 1984
= 163 17
* 163 208
= 5253 235
* 161 208
* 127 208
= 5255 5256
= 161 127
imp 5257 5258
* 1832 208
= 5260 236
= 1832 5
imp 5261 5262
all 5263
spec 244 163 1984
spec 5264 17 5265
spec 5259 1 5266
* 161 1
= 5268 701
* 161 255
= 5270 1
* 1433 5
* 1835 17
= 5273 1
spec 4419 17 4420
subst 5274 161 1565 5275 1984
* 5 1788
= 1 5273
* 1788 5
* 5042 17
= 5280 1
* 127 5000
* 142 1560
= 5283 1
* 2227 142
* 1565 1
* 17 1339
= 5286 5287
* 163 1
* 127 59
= 5289 5290
all 5291
spec 86 5 1984
spec 5292 127 5293
spec 5288 142 5294
* 163 142
= 5270 4418
* 1 142
= 1339 5298
spec 66 127 1984
spec 5299 5 5300
refl 5296
law 5302
subst 5297 163 2227 5301 5303
= 1 5270
* 142 70
= 5268 5306
* 1304 1
* 255 59
= 5308 5309
all 5310
spec 86 127 1984
spec 5311 5 5312
spec 5307 142 5313
subst 5305 5296 5282 5314 5303
subst 5284 5296 5285 5304 5315
subst 5284 5285 5277 5295 5316
* 127 1337
* 142 3945
= 5319 1339
spec 4419 5 4420
refl 5318
law 5322
subst 5320 1337 5000 5321 5323
* 5042 1
* 142 1306
= 5325 5326
spec 5311 142 5312
spec 5327 5 5328
subst 5281 5318 5282 5324 5329
subst 5281 5282 5277 5317 5330
= 5273 2224
refl 5272
law 5333
subst 5332 1433 1788 4421 5334
subst 5274 5279 5277 5331 5335
subst 5278 5272 5277 5336 5334
subst 5271 5285 5277 5295 5304
subst 5271 5277 5272 5337 5338
subst 5271 5272 1565 5276 5339
subst 5269 142 208 1984 5340
mp 5254 5267 5341
mp 5252 1984 5342
intro 5343
gen 5344
mp 5249 5251 5345
intro 5346
dne 5347
mp 1164 5246 5348
intro 5349
mp 705 1984 5350
intro 5351
gen 5352
mp 1531 1984 5353
intro 5354
dne 5355
intro 5356
intro 5357
gen 5358
gen 5359
gen 5360
mp 1542 5245 5361
intro 5362
* 1433 1
= 5364 161
imp 5365 89
all 5366
imp 5367 89
spec 5366 1 1984
= 5272 1
* 127 70
* 142 163
= 5372 1339
refl 5371
law 5374
subst 5373 70 5 1984 5375
* 1 1570
= 1 5372
= 5372 1
* 127 2224
* 142 2227
= 5381 1
* 1 757
* 5 1433
= 5384 59
spec 5299 17 5300
refl 5383
law 5387
subst 5385 757 1570 5386 5388
* 2261 17
* 5000 1
* 5 1339
= 5391 5392
spec 86 1 1984
spec 85 127 5394
spec 5393 17 5395
* 701 17
* 1337 127
= 5398 2261
spec 5299 1 5300
refl 5397
law 5401
subst 5399 701 2261 5400 5402
= 1 5398
* 142 59
= 5157 5405
spec 5311 1 5312
spec 5406 17 5407
subst 5404 5397 5380 5408 5402
subst 5382 5397 5390 5403 5409
subst 5382 5390 5383 5396 5410
subst 5382 5383 5377 5389 5411
subst 5373 70 2224 4902 5375
subst 5379 5380 5377 5412 5413
subst 5378 5371 5377 5414 5375
* 1570 1
= 5279 1
* 17 2261
= 5282 1
* 2224 127
* 2227 1
* 5 701
= 5421 5422
spec 85 17 5394
spec 5423 127 5424
* 70 127
= 5296 5298
refl 5426
law 5428
subst 5427 70 2224 4902 5429
= 1 5296
all 5406
spec 86 17 1984
spec 5432 1 5433
spec 5291 127 5434
subst 5431 5426 5418 5435 5429
subst 5419 5426 5420 5430 5436
subst 5419 5420 5377 5425 5437
* 17 701
= 5318 701
refl 5439
law 5441
subst 5440 701 2261 5400 5442
* 1788 1
* 127 1339
= 5444 5445
spec 5432 127 5433
spec 5446 1 5447
subst 5417 5439 5418 5443 5448
subst 5417 5418 5377 5438 5449
= 5272 64
refl 1528
law 5452
subst 5451 757 1570 5386 5453
subst 5370 5416 5377 5450 5454
subst 5370 5377 5371 5415 5455
subst 5370 5371 163 5376 5456
mp 1529 5369 5457
intro 5458
mp 5368 1984 5459
intro 5460
gen 5461
mp 1166 1984 5462
intro 5463
dne 5464
intro 5465
gen 5466
gen 5467
gen 5468
mp 1536 5363 5469
intro 5470
= 25 17
imp 5472 89
all 5473
imp 5474 89
= 128 127
imp 5476 89
all 5477
imp 5478 89
imp 602 1256
all 5480
imp 5481 89
imp 731 5482
imp 5483 89
imp 5484 89
imp 606 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5479 5490
= 25 142
imp 5492 89
all 5493
imp 5494 89
imp 5495 1521
all 5496
spec 1524 5 1984
spec 5497 5 5498
spec 5491 1 5499
spec 107 5 1984
mp 5475 5500 5501
gen 5502
gen 5503
mp 1527 5471 5504
intro 5505
= 25 276
imp 5507 89
all 5508
imp 5509 89
imp 5510 1521
all 5511
all 5512
imp 1524 5513
all 5514
= 25 0
imp 5516 89
all 5517
imp 5518 89
imp 5519 1521
all 5520
all 5521
ind 1524
imp 399 1192
all 5524
imp 5525 89
imp 92 5526
imp 5527 89
imp 5528 89
imp 731 5529
imp 5530 89
spec 1519 1 1984
= 70 17
imp 5533 89
all 5534
imp 5535 89
imp 399 399
imp 731 5537
all 5538
imp 5539 89
imp 5536 5540
imp 5541 89
imp 5542 89
imp 1167 5543
imp 5544 89
spec 1190 5 1984
mp 5519 5546 1984
subst 1237 5 0 5547 3326
spec 1200 1 1984
subst 5545 0 5 5548 5549
mp 5531 5532 5550
intro 5551
intro 5552
gen 5553
gen 5554
mp 5522 5523 5555
imp 1216 1153
= 1219 17
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 819 5562
imp 5563 89
imp 874 5564
imp 5565 89
imp 5557 5566
imp 5567 89
imp 5568 89
all 5569
spec 1254 1 1984
spec 1253 5 5571
imp 1512 89
all 5573
imp 5574 89
imp 1390 89
all 5576
= 25 255
imp 5578 89
all 5579
imp 5580 89
imp 5581 1521
= 25 500
imp 5583 89
all 5584
imp 5585 89
imp 5586 1521
all 5587
spec 5588 1 1984
spec 5582 17 5589
= 7 253
imp 5591 89
all 5592
imp 5593 89
spec 715 1 1984
spec 714 127 5595
= 128 253
imp 5597 89
all 5598
imp 5599 89
imp 936 201
imp 1492 5601
= 444 17
imp 5603 89
all 5604
imp 5605 89
= 444 5
imp 5607 89
all 5608
imp 5609 89
imp 123 5610
imp 5606 5611
all 5612
spec 140 208 1984
spec 5613 17 5614
spec 5602 276 5615
mp 5565 1984 1984
intro 5617
intro 5618
mp 5567 1984 5619
intro 5620
dne 5621
= 0 17
imp 5623 89
= 2 127
imp 5625 89
all 5626
imp 5627 89
imp 2794 89
imp 5629 692
imp 112 5630
spec 225 0 1984
spec 5631 17 5632
spec 112 17 1984
mp 5628 5633 5634
refl 0
law 5636
subst 206 0 17 1984 5637
mp 1216 1984 5638
intro 5639
mp 5624 5635 5640
mp 874 5622 5641
mp 819 1984 1984
intro 5643
intro 5644
mp 5563 5642 5645
intro 5646
dne 5647
mp 819 5616 5648
mp 5600 5649 1984
mp 5594 5596 5650
mp 772 5590 5651
imp 659 1374
all 5653
imp 5654 89
imp 606 5655
imp 5656 89
imp 5657 89
imp 602 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
spec 5661 1 1984
= 17 127
imp 5163 5665
= 371 255
imp 5667 89
all 5668
imp 5669 89
+ 1306 127
= 5671 142
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 1432 5676
imp 5677 89
imp 5670 5678
imp 5679 89
imp 5666 5680
imp 5681 89
imp 659 731
imp 606 5683
all 5684
imp 5685 89
imp 602 5686
imp 5687 89
imp 5688 89
imp 399 5689
imp 5690 89
imp 5691 5660
imp 5682 5692
= 5 142
imp 5167 5694
= 371 500
imp 5696 89
all 5697
imp 5698 89
+ 3963 17
= 5700 255
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 983 5705
imp 5706 89
imp 5699 5707
imp 5708 89
imp 5695 5709
imp 5710 89
imp 395 731
imp 399 5712
all 5713
imp 5714 89
imp 659 5715
imp 5716 89
imp 5717 89
imp 731 5718
imp 5719 89
imp 395 5683
all 5721
imp 5722 89
imp 602 5723
imp 5724 89
imp 5725 89
imp 659 5726
imp 5727 89
imp 5720 5728
imp 5711 5729
all 5730
= 500 0
imp 5732 1487
= 371 391
imp 5734 89
all 5735
imp 5736 89
+ 4537 17
= 5738 127
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 554 5743
imp 5744 89
imp 5737 5745
imp 5746 89
imp 5733 5747
imp 5748 89
imp 510 731
imp 399 5750
all 5751
imp 5752 89
imp 395 5753
imp 5754 89
imp 5755 89
imp 731 5756
imp 5757 89
imp 510 1265
all 5759
imp 5760 89
imp 399 5761
imp 5762 89
imp 5763 89
imp 395 5764
imp 5765 89
imp 5758 5766
imp 5749 5767
all 5768
all 5769
spec 1517 127 1984
spec 5770 17 5771
spec 5731 5 5772
spec 5693 1 5773
mp 1504 5774 1984
mp 1390 5775 1984
mp 1512 5664 5776
intro 5777
mp 5663 1984 5778
intro 5779
gen 5780
mp 5577 5652 5781
intro 5782
dne 5783
mp 5575 1984 5784
intro 5785
gen 5786
mp 5570 5572 5787
intro 5788
dne 5789
mp 1521 1984 5790
intro 5791
subst 5545 0 5 5223 5549
mp 5531 5532 5793
intro 5794
mp 1521 1984 5795
intro 5796
mp 4956 5792 5797
intro 5798
dne 5799
intro 5800
gen 5801
gen 5802
intro 5803
gen 5804
mp 5515 5556 5805
mp 1525 5506 5806
intro 5807
imp 602 5683
all 5809
imp 5810 89
imp 602 5811
imp 5812 89
imp 5813 89
imp 606 5814
imp 5815 89
imp 5816 5660
imp 659 1256
all 5818
imp 5819 89
imp 731 5820
imp 5821 89
imp 5822 89
imp 602 5823
imp 5824 89
imp 399 5683
all 5826
imp 5827 89
imp 602 5828
imp 5829 89
imp 5830 89
imp 731 5831
imp 5832 89
imp 5825 5833
all 5834
spec 1276 17 1984
spec 5835 127 5836
spec 5817 1 5837
+ 142 1306
= 1315 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
+ 142 3962
+ 255 3963
= 5847 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5691 5816
imp 5855 5856
* 391 5
+ 255 5858
+ 127 4537
= 5859 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 602 5712
all 5868
imp 5869 89
imp 659 5870
imp 5871 89
imp 5872 89
imp 606 5873
imp 5874 89
imp 5875 5720
imp 5867 5876
all 5877
* 506 5
+ 142 5879
* 506 1
+ 127 5881
= 5880 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 606 5750
all 5890
imp 5891 89
imp 395 5892
imp 5893 89
imp 5894 89
imp 399 5895
imp 5896 89
imp 5897 5758
imp 5889 5898
all 5899
all 5900
spec 1395 127 1984
spec 5901 5 5902
spec 5878 17 5903
spec 5857 1 5904
imp 5163 1217
+ 1306 5
= 5907 142
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 1442 5912
imp 5913 89
imp 5670 5914
imp 5915 89
imp 5906 5916
imp 5917 89
+ 17 3962
= 5919 5848
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5918 5926
= 1 142
imp 1236 5928
= 1239 255
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 249 5934
imp 5935 89
imp 688 5936
imp 5937 89
imp 5929 5938
imp 5939 89
+ 500 701
= 1292 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5940 5948
all 5949
spec 1484 17 1984
spec 5950 127 5951
spec 5927 5 5952
mp 1504 5953 1984
mp 5846 5905 5954
mp 1390 5955 1984
mp 1382 5838 5956
intro 5957
intro 5958
gen 5959
gen 5960
gen 5961
gen 5962
mp 1518 5808 5963
intro 5964
imp 1216 206
+ 163 1
= 5967 142
imp 5968 89
imp 1401 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 874 5974
imp 5975 89
imp 5966 5976
imp 5977 89
imp 5978 89
all 5979
= 1202 255
imp 5981 89
imp 819 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 688 5987
imp 5988 89
imp 1419 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
spec 1427 17 1984
spec 5994 5 5995
+ 255 1339
= 1338 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
spec 6002 1 1984
+ 5 70
* 17 0
+ 127 6007
= 6006 6008
spec 1476 0 1984
= 1292 1
+ 163 17
= 6012 1
* 127 0
+ 142 6014
= 1 6015
= 6015 1
add0 127
law 6018
= 6015 143
mul0 17
law 6021
refl 6008
law 6023
subst 6020 6007 0 6022 6024
subst 6017 2900 127 6019 6025
subst 6016 6008 127 6026 6024
= 5 127
imp 1216 6028
+ 701 17
= 6030 142
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 1038 6035
imp 6036 89
imp 874 6037
imp 6038 89
imp 6029 6039
imp 6040 89
imp 1486 1236
= 162 255
imp 6043 89
imp 1442 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 768 6049
imp 6050 89
imp 6042 6051
imp 6052 89
imp 1486 5928
+ 1339 5
= 6055 255
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 1401 6060
imp 6061 89
imp 768 6062
imp 6063 89
imp 6054 6064
imp 6065 89
imp 6066 5968
imp 6053 6067
imp 5163 1236
= 7 500
imp 6070 89
all 6071
imp 6072 89
+ 3945 1
= 6074 500
imp 6075 89
imp 6073 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 5670 6081
imp 6082 89
imp 6069 6083
imp 6084 89
= 1 255
imp 5163 6086
= 5907 500
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 1442 6092
imp 6093 89
imp 5670 6094
imp 6095 89
imp 6087 6096
imp 6097 89
imp 6098 1444
imp 6085 6099
all 6100
= 1402 391
imp 6102 89
imp 1401 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 874 6108
imp 6109 89
imp 1397 6110
imp 6111 89
= 1 500
imp 1216 6113
= 1219 391
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 819 6119
imp 6120 89
imp 874 6121
imp 6122 89
imp 6114 6123
imp 6124 89
= 1202 500
imp 6125 6126
imp 6112 6127
all 6128
all 6129
spec 1472 127 1984
spec 6130 17 6131
spec 6101 1 6132
spec 6068 5 6133
mp 5978 6134 1984
mp 6041 6135 1984
subst 6013 127 6008 6027 6136
+ 2224 5
= 1 6012
= 6012 42
refl 1239
law 6141
subst 6140 70 2224 4902 6142
subst 6139 1239 6138 6143 6142
+ 5 2224
spec 2344 2224 2345
= 1292 25
refl 6006
law 6148
subst 6147 70 2224 4902 6149
subst 6011 6145 6138 6146 6150
subst 6011 6138 1239 6144 6151
subst 6011 1239 6008 6137 6152
mp 6009 6010 6153
intro 6154
mp 1478 6005 6155
intro 6156
mp 6004 1984 6157
intro 6158
gen 6159
mp 5980 5996 6160
intro 6161
dne 6162
intro 6163
gen 6164
gen 6165
gen 6166
mp 1485 5965 6167
intro 6168
imp 1486 1216
+ 1433 1
= 6171 255
imp 6172 89
imp 1442 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 768 6178
imp 6179 89
imp 6170 6180
imp 6181 89
imp 6066 1406
imp 6182 6183
imp 768 6184
imp 6098 1447
imp 6085 6186
imp 5670 6187
all 6188
imp 6126 89
imp 819 6190
imp 6191 89
imp 6125 6192
imp 6112 6193
imp 874 6194
all 6195
all 6196
spec 1466 127 1984
spec 6197 17 6198
spec 6189 5 6199
spec 6185 1 6200
mp 874 6201 5641
mp 1413 6202 1984
mp 1230 6203 1984
mp 1203 1984 1984
intro 6205
intro 6206
mp 1205 6204 6207
intro 6208
dne 6209
mp 1203 1984 6210
intro 6211
= 839 1
mp 1218 1984 1984
intro 6214
intro 6215
mp 1229 1984 6216
intro 6217
dne 6218
mp 1216 6219 1984
spec 3 1 1984
= 839 13
= 757 1
= 757 2224
subst 6224 17 0 1984 4624
subst 6223 2164 0 2167 6225
refl 1202
law 6227
subst 6222 69 0 6226 6228
subst 6213 2 1 6221 6229
subst 6213 1 127 6220 6230
mp 1203 1984 6231
intro 6232
mp 1537 6212 6233
intro 6234
dne 6235
intro 6236
intro 6237
gen 6238
gen 6239
gen 6240
gen 6241
mp 1473 6169 6242
intro 6243
mp 1410 1984 1984
intro 6245
intro 6246
mp 1412 1984 6247
intro 6248
dne 6249
mp 874 6250 1984
= 839 142
imp 6252 89
imp 1492 6253
imp 6254 89
= 1493 255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 1492 6260
imp 6261 89
imp 1432 6257
imp 6263 89
+ 1835 1
= 6265 500
imp 6266 89
imp 6073 6267
imp 6268 89
= 127 1
imp 1487 89
imp 6270 6271
+ 1433 5
= 6273 255
imp 6274 89
imp 888 6275
imp 6276 89
= 444 500
imp 6278 89
all 6279
imp 6280 89
+ 1835 17
= 6282 500
imp 6283 89
imp 6281 6284
imp 6285 89
+ 1304 1
= 6287 500
imp 6288 89
imp 6073 6289
imp 6290 89
= 142 5
imp 6292 1450
imp 6293 89
imp 6291 6294
imp 6286 6295
= 254 391
imp 6297 89
all 6298
imp 6299 89
+ 1872 127
= 6301 391
imp 6302 89
imp 6300 6303
imp 6304 89
= 7 391
imp 6306 89
all 6307
imp 6308 89
+ 3962 1
= 6310 391
imp 6311 89
imp 6309 6312
imp 6313 89
= 255 5
imp 6270 89
imp 6315 6316
imp 6317 89
imp 6314 6318
imp 6305 6319
all 6320
= 444 506
imp 6322 89
all 6323
imp 6324 89
+ 1824 17
= 6326 506
imp 6327 89
imp 6325 6328
imp 6329 89
= 7 506
imp 6331 89
all 6332
imp 6333 89
+ 5858 1
= 6335 506
imp 6336 89
imp 6334 6337
imp 6338 89
= 500 5
imp 6340 1450
imp 6341 89
imp 6339 6342
imp 6330 6343
all 6344
all 6345
= 444 555
imp 6347 89
all 6348
imp 6349 89
+ 4501 17
= 6351 555
imp 6352 89
imp 6350 6353
imp 6354 89
= 7 555
imp 6356 89
all 6357
imp 6358 89
+ 5879 1
= 6360 555
imp 6361 89
imp 6359 6362
imp 6363 89
imp 6364 1452
imp 6355 6365
all 6366
all 6367
all 6368
= 1434 1916
imp 6370 89
imp 1432 6371
imp 6372 89
= 1443 1916
imp 6374 89
imp 1442 6375
imp 6376 89
imp 6377 1452
imp 6373 6378
all 6379
all 6380
all 6381
all 6382
spec 1459 255 1984
spec 6383 142 6384
spec 6369 127 6385
spec 6346 5 6386
spec 6321 1 6387
spec 6296 17 6388
mp 6277 6389 1984
mp 6264 6390 1984
mp 1487 1984 1984
intro 6392
intro 6393
mp 6272 6391 6394
intro 6395
dne 6396
subst 6269 5 17 6397 1984
intro 6398
mp 1432 1984 1984
mp 6256 6400 1984
intro 6401
mp 6264 6399 6402
mp 1438 1984 6403
intro 6404
gen 6405
mp 6258 1984 6406
intro 6407
dne 6408
intro 6409
mp 6259 1984 1984
intro 6411
intro 6412
mp 6261 1984 6413
intro 6414
dne 6415
mp 6259 6410 6416
intro 6417
mp 1492 1984 1984
intro 6419
intro 6420
mp 6261 1984 6421
intro 6422
dne 6423
mp 1492 6418 6424
intro 6425
imp 1486 5694
imp 768 6262
imp 6428 89
imp 6427 6429
mp 6428 1984 1984
intro 6431
intro 6432
mp 6430 1984 6433
intro 6434
dne 6435
mp 768 6436 1984
mp 6262 6426 6437
intro 6438
mp 1403 1984 1984
intro 6440
intro 6441
mp 1405 1984 6442
intro 6443
dne 6444
mp 1403 6439 6445
intro 6446
mp 1401 1984 1984
intro 6448
intro 6449
mp 1405 1984 6450
intro 6451
dne 6452
mp 1401 6447 6453
intro 6454
mp 1406 6455 1984
mp 6255 1984 6456
intro 6457
gen 6458
mp 1408 6251 6459
intro 6460
dne 6461
intro 6462
intro 6463
intro 6464
gen 6465
gen 6466
gen 6467
gen 6468
mp 1467 6244 6469
intro 6470
= 255 208
imp 6472 89
all 6473
spec 746 142 1984
= 371 276
imp 6476 89
all 6477
imp 6478 89
= 371 253
imp 6480 89
all 6481
imp 6482 89
= 254 5
imp 6484 89
all 6485
imp 6486 89
imp 6487 692
imp 6483 6488
imp 123 692
imp 688 6490
all 6491
spec 140 51 1984
spec 6492 183 6493
spec 6489 142 6494
imp 112 475
spec 190 0 1984
spec 6496 17 6497
mp 5628 6498 5634
mp 6479 6495 6499
intro 6400
intro 6501
mp 1437 1984 6502
intro 6503
dne 6504
mp 1432 6500 6505
mp 5670 6475 6506
= 142 17
imp 1448 89
imp 6508 6509
imp 6510 89
= 254 6
imp 6512 89
all 6513
imp 6514 89
* 208 142
+ 6516 127
= 6517 500
imp 6518 89
imp 6515 6519
imp 6520 89
+ 2226 5
= 6522 500
imp 6523 89
imp 188 6524
imp 6525 89
= 128 255
imp 6527 89
all 6528
imp 6529 89
= 3372 127
imp 6531 89
all 6532
imp 6533 89
= 3384 5
imp 6535 89
all 6536
imp 6537 89
= 8 500
imp 6539 89
all 6540
imp 6541 89
= 255 1
imp 6542 6543
imp 6538 6544
spec 229 142 1984
spec 6545 17 6546
= 444 183
imp 6548 89
all 6549
imp 6550 89
+ 2231 17
= 6552 391
+ 58 142
= 6554 391
imp 6555 772
imp 6553 6556
imp 6551 6557
= 254 276
imp 6559 89
all 6560
imp 6561 89
* 183 5
+ 6563 127
= 6564 506
* 183 1
+ 6566 255
= 6567 506
imp 6568 219
imp 6565 6569
imp 6562 6570
all 6571
+ 256 1
= 6573 253
imp 6574 89
all 6575
imp 6576 89
+ 2137 142
= 6578 555
= 282 555
imp 6580 219
imp 6579 6581
imp 6577 6582
all 6583
all 6584
= 262 1916
= 265 1916
imp 6587 219
imp 6586 6588
imp 260 6589
all 6590
all 6591
all 6592
= 262 1951
= 265 1951
imp 6595 219
imp 6594 6596
imp 260 6597
all 6598
all 6599
all 6600
all 6601
spec 274 500 1984
spec 6602 1 6603
spec 6593 5 6604
spec 6585 127 6605
spec 6572 17 6606
spec 6558 142 6607
mp 188 6608 1984
mp 6523 6609 1984
mp 6518 6610 1984
mp 6534 6547 6611
= 6573 183
imp 6613 89
all 6614
imp 6615 89
* 6 255
+ 6617 142
= 6618 391
+ 58 17
= 6620 391
imp 6621 6542
imp 6619 6622
imp 6616 6623
+ 501 1
= 6625 276
imp 6626 89
all 6627
imp 6628 89
+ 6563 255
= 6630 506
+ 6566 127
= 6632 506
imp 6633 219
imp 6631 6634
imp 6629 6635
all 6636
+ 1115 1
= 6638 253
imp 6639 89
all 6640
imp 6641 89
+ 2137 500
= 6643 555
imp 6644 6581
imp 6642 6645
all 6646
all 6647
spec 6593 127 6604
spec 6648 5 6649
spec 6637 142 6650
spec 6624 17 6651
mp 6515 6652 1984
mp 6518 6653 1984
mp 6523 6654 1984
mp 6530 6612 6655
mp 6508 1984 6656
+ 6516 5
= 6517 6658
= 3689 42
imp 6660 6508
= 3373 13
imp 6662 6315
all 6663
spec 46 127 1984
spec 6664 5 6665
spec 6661 6516 6666
= 6618 1
= 391 1
= 6552 6620
refl 142
law 6671
subst 6086 142 17 6656 6672
refl 6522
law 6674
subst 6670 17 142 6673 6675
= 1 6552
subst 6677 6522 500 1984 6675
subst 6669 6522 6658 6676 6678
subst 6668 500 6658 6679 1984
mp 6659 6667 6680
mp 1448 6657 6681
intro 6682
intro 6683
mp 6523 1984 1984
intro 6685
intro 6686
mp 6525 1984 6687
intro 6688
dne 6689
mp 6523 6684 6690
intro 6691
mp 188 1984 1984
intro 6693
intro 6694
mp 6525 1984 6695
intro 6696
dne 6697
mp 188 6692 6698
intro 6699
+ 2261 17
= 6701 391
imp 6702 89
imp 5610 6703
imp 6704 89
subst 6705 255 208 1984 1984
mp 6526 6700 6706
intro 6707
mp 6518 1984 1984
intro 6709
intro 6710
mp 6520 1984 6711
intro 6712
dne 6713
mp 6518 6708 6714
intro 6715
mp 6515 1984 1984
intro 6717
intro 6718
mp 6520 1984 6719
intro 6720
dne 6721
mp 6515 6716 6722
intro 6723
= 6573 5
imp 6725 89
all 6726
imp 6727 89
+ 4418 142
= 6729 391
imp 6730 89
imp 6728 6731
imp 6732 89
subst 6733 255 208 1984 1984
mp 6521 6724 6734
mp 6511 1984 6735
intro 6736
gen 6737
mp 6474 6507 6738
intro 6739
dne 6740
intro 6741
intro 6742
gen 6743
gen 6744
gen 6745
gen 6746
gen 6747
gen 6748
mp 1460 6471 6749
intro 6750
= 1202 142
imp 6752 89
imp 819 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 692 6761
spec 1214 5 1984
spec 6762 1 6763
spec 5631 1 5632
spec 112 1 1984
mp 112 6765 6766
subst 206 0 1 1984 5637
mp 206 1984 6768
intro 6769
mp 5629 6767 6770
mp 692 6764 6771
imp 5980 89
imp 1486 206
imp 1447 89
all 6775
imp 6776 89
imp 768 6777
imp 6778 89
imp 6774 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
spec 6782 5 1984
imp 1406 6182
imp 1447 6085
all 6787
imp 6192 6112
all 6789
all 6790
spec 1417 127 1984
spec 6791 17 6792
spec 6788 5 6793
spec 6786 1 6794
mp 1206 6795 1984
mp 1413 6785 6796
intro 6797
mp 6784 1984 6798
intro 6799
gen 6800
mp 1208 1984 6801
intro 6802
dne 6803
mp 6773 1984 6804
intro 6805
gen 6806
mp 1211 6772 6807
intro 6808
dne 6809
mp 1426 1984 6810
intro 6811
= 0 0
imp 206 6813
* 5 0
+ 6815 1
= 6816 17
imp 6817 89
imp 249 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 692 6823
imp 6824 89
imp 6814 6825
imp 6826 89
spec 1424 0 1984
intro 5637
mp 6814 1984 6829
imp 692 5629
spec 204 0 1984
spec 6831 1 6832
mp 692 6833 1984
refl 1
law 6835
subst 1153 1 0 1984 6836
mp 2794 6834 6837
intro 6838
dne 6839
intro 6840
mp 6824 6830 6841
intro 6842
mp 6827 6828 6843
intro 6844
mp 1426 1984 6845
intro 6846
mp 207 6812 6847
intro 6848
dne 6849
gen 6850
gen 6851
mp 1428 6751 6852
intro 6853
spec 6831 17 6832
= 371 183
imp 6856 89
all 6857
imp 6858 89
imp 201 692
imp 6859 6860
spec 6492 208 6493
spec 6861 17 6862
spec 6496 1 6497
mp 112 6864 6766
mp 475 6863 6865
mp 1205 1984 5645
intro 6867
dne 6868
mp 819 6866 6869
mp 874 6855 6870
refl 17
law 6872
subst 1217 17 0 1984 6873
mp 5623 6871 6874
intro 6875
dne 6876
intro 6877
mp 1397 1984 6878
spec 1407 1 1984
mp 1206 6880 1984
intro 6881
intro 6882
mp 1410 6879 6883
intro 6884
intro 6885
gen 6886
gen 6887
gen 6888
gen 6889
mp 1418 6854 6890
intro 6891
+ 127 69
+ 0 70
= 6893 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
spec 1302 1 1984
spec 1301 5 6902
+ 142 69
= 6904 6894
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
+ 142 70
= 6893 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
+ 142 163
+ 255 701
= 6920 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
+ 255 163
+ 17 701
= 6929 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
= 6920 6930
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6937 6944
imp 6928 6945
+ 255 1337
= 6947 1349
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
= 6947 1340
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 1347 6961
imp 6954 6962
all 6963
spec 1335 1 1984
spec 1334 5 6965
spec 6964 17 6966
spec 6946 0 6967
+ 127 70
= 6904 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
= 1292 6921
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6937 6983
spec 1359 1 1984
spec 1358 17 6985
spec 6984 5 6986
= 70 255
imp 6988 89
all 6989
imp 6990 89
+ 255 3962
+ 17 3963
= 6992 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 6937
imp 6991 7001
= 701 500
imp 7003 89
all 7004
imp 7005 89
+ 127 5858
+ 17 4537
= 7007 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 1347
imp 7006 7016
all 7017
spec 1369 1 1984
spec 1368 127 7019
spec 7018 17 7020
spec 7002 5 7021
mp 1379 1984 1984
intro 7023
intro 7024
mp 1381 1984 7025
intro 7026
dne 7027
mp 606 1984 1984
intro 7029
intro 7030
mp 1378 7028 7031
intro 7032
dne 7033
mp 606 7022 7034
mp 1314 7035 1984
mp 6976 6987 7036
mp 6919 6968 7037
spec 1372 1 1984
spec 1371 17 7039
mp 399 1984 1984
intro 7041
intro 7042
mp 1381 1984 7043
intro 7044
dne 7045
mp 399 7040 7046
mp 6911 7038 7047
mp 6901 6903 7048
mp 731 1984 7049
mp 606 1984 7034
imp 659 399
imp 602 7052
all 7053
imp 7054 89
imp 6991 7055
imp 7056 89
imp 7057 89
imp 3890 7058
mp 7057 1984 1984
intro 7060
intro 7061
mp 7059 1984 7062
intro 7063
dne 7064
mp 7054 1984 1984
intro 7066
intro 7067
mp 7056 7065 7068
intro 7069
dne 7070
spec 7053 1 7071
+ 255 69
= 7073 6894
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
spec 1301 127 6902
= 7073 6912
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
+ 500 163
= 7089 6921
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
= 7089 6930
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 6937 7103
imp 7096 7104
+ 391 1337
= 7106 1349
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
= 7106 1340
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 1347 7120
imp 7113 7121
all 7122
spec 1334 127 6965
spec 7123 17 7124
spec 7105 0 7125
+ 255 70
= 6904 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
spec 6984 127 6986
= 70 500
imp 7136 89
all 7137
imp 7138 89
= 5859 7008
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 6937
imp 7139 7147
= 701 391
imp 7149 89
all 7150
imp 7151 89
+ 127 5879
+ 17 5881
= 7153 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 1347
imp 7152 7162
all 7163
spec 1368 142 7019
spec 7164 17 7165
spec 7148 127 7166
mp 602 7167 1984
+ 142 3963
= 6992 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
+ 500 5858
= 7177 7008
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
+ 17 5858
+ 500 4537
= 7185 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7184 7193
+ 17 5879
= 7195 5882
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7161 7202
all 7203
spec 1359 142 1984
spec 7204 127 7205
spec 7194 17 7206
mp 7176 7207 1984
mp 5855 7168 7208
mp 7134 7135 7209
mp 7088 7126 7210
mp 399 7040 1984
mp 6911 7211 7212
mp 7080 7081 7213
mp 606 7072 7214
mp 602 7215 1984
intro 7216
intro 7217
gen 7218
mp 1384 7051 7219
intro 7220
mp 1387 7050 7221
intro 7222
intro 7223
intro 7224
gen 7225
gen 7226
gen 7227
gen 7228
mp 1396 6892 7229
intro 7230
+ 0 1339
= 1338 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
+ 17 6014
= 7240 1293
imp 7241 89
all 7242
imp 7243 89
spec 7237 0 1984
+ 5 6007
= 7246 6894
spec 7242 1 1984
= 7240 1
= 163 1
+ 0 163
= 1 7251
= 7251 1
+ 0 2224
spec 3 2224 1984
= 7251 2
refl 6894
law 7257
subst 7256 70 2224 4902 7258
subst 7253 7254 2224 7255 7259
subst 7252 6894 2224 7260 7258
subst 7250 2224 6894 7261 4902
subst 4901 70 5 1984 4904
subst 1449 70 6894 7262 7263
= 7240 25
refl 7246
law 7266
subst 7265 6007 0 6022 7267
subst 7249 2272 5 2909 7268
subst 7249 5 6894 7264 7269
mp 7247 7248 7270
intro 7271
mp 7244 7245 7272
intro 7273
mp 7239 1984 7274
intro 7275
gen 7276
mp 1166 1984 7277
intro 7278
dne 7279
intro 7280
gen 7281
gen 7282
mp 1373 7231 7283
intro 7284
+ 127 3963
= 5847 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
+ 142 4537
= 5859 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
+ 500 5879
+ 255 5881
= 7302 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
* 391 757
+ 255 7311
= 7312 7294
imp 7313 89
all 7314
imp 7315 89
spec 7308 69 1984
* 500 69
+ 142 7318
* 500 70
+ 127 7320
= 7319 7321
spec 7314 70 1984
= 7312 1
* 4679 5
+ 142 7325
* 391 127
* 7327 17
+ 255 7328
= 7329 1
+ 255 4679
= 7331 1
= 5847 1
+ 127 5118
* 7327 5
+ 142 7335
= 7336 1
* 17 500
* 1 7338
+ 7339 127
* 391 163
+ 142 7341
= 1 7342
= 7342 1
+ 127 7339
spec 3690 7339 3691
= 7342 143
= 7341 1
* 500 2224
* 391 2227
= 7350 1
* 1 4679
* 5 7327
= 7353 59
* 1 391
= 4537 7355
spec 66 500 1984
spec 7356 17 7357
refl 7352
law 7359
subst 7354 4679 7338 7358 7360
* 1 500
* 7362 17
* 5 391
* 7364 1
* 5 4537
= 7365 7366
spec 85 500 5394
spec 7367 17 7368
* 3963 17
* 5858 127
= 7371 2261
spec 7356 1 7357
refl 7370
law 7374
subst 7372 3963 7362 7373 7375
= 1 7371
* 5858 1
* 391 59
= 7378 7379
* 5879 1
* 506 59
= 7381 7382
all 7383
spec 86 500 1984
spec 7384 1 7385
spec 7380 17 7386
subst 7377 7370 7349 7387 7375
subst 7351 7370 7363 7376 7388
subst 7351 7363 7352 7369 7389
subst 7351 7352 7339 7361 7390
= 7341 4537
refl 7320
law 7393
subst 7392 70 2224 4902 7394
subst 7348 7349 7339 7391 7395
refl 7321
law 7397
subst 7347 7320 7339 7396 7398
subst 7344 7345 7340 7346 7399
subst 7343 7321 7340 7400 7398
= 7336 143
= 7335 1
* 7338 1
* 127 391
* 7405 5
= 7406 1
* 17 7362
* 127 7364
= 7409 1
* 2224 500
spec 5423 500 5424
* 70 500
* 163 391
= 7414 7355
refl 7413
law 7416
subst 7415 70 2224 4902 7417
= 1 7414
spec 5291 500 5434
subst 7419 7413 7408 7420 7417
subst 7410 7413 7411 7418 7421
subst 7410 7411 7339 7412 7422
* 17 3963
* 127 5858
= 7425 701
refl 7424
law 7427
subst 7426 3963 7362 7373 7428
* 7405 1
* 127 4537
= 7430 7431
spec 5432 500 5433
spec 7432 1 7433
subst 7407 7424 7408 7429 7434
subst 7407 7408 7339 7423 7435
= 7335 64
refl 5118
law 7438
subst 7437 4679 7338 7358 7439
subst 7403 7404 7339 7436 7440
refl 7334
law 7442
subst 7402 5118 7339 7441 7443
subst 7337 7345 7340 7346 7444
subst 7337 7340 7321 7401 7445
+ 142 64
= 5847 7447
= 1 7327
refl 4679
law 7450
subst 7449 4679 255 1984 7451
refl 1307
law 7453
subst 7448 255 4679 7452 7454
subst 7333 7334 7321 7446 7455
subst 7332 1307 7321 7456 1984
+ 255 2224
= 7329 7458
refl 7326
law 7460
subst 7459 4679 255 1984 7461
subst 7330 1305 7321 7457 7462
* 5 7338
+ 7464 142
= 1 7329
+ 142 7464
spec 3374 7464 3375
= 7329 3372
= 7328 1
* 7338 5
* 7405 17
= 7472 1
* 5 500
* 17 7474
* 17 391
* 127 7476
= 7477 1
* 2334 500
= 5416 5439
spec 5292 17 5293
spec 7480 500 7481
* 69 500
* 757 391
= 7484 7355
refl 7483
law 7486
subst 7485 69 2334 4652 7487
= 1 7484
= 1528 5371
spec 5432 5 5433
spec 7490 500 7491
subst 7489 7483 7475 7492 7487
subst 7478 7483 7479 7488 7493
subst 7478 7479 7464 7482 7494
* 17 3962
* 391 17
* 127 7497
= 7498 701
spec 7356 5 7357
refl 7496
law 7501
subst 7499 3962 7474 7500 7502
spec 7432 5 7433
subst 7473 7496 7475 7503 7504
subst 7473 7475 7464 7495 7505
= 7328 2224
refl 7325
law 7508
subst 7507 4679 7338 7358 7509
subst 7470 7471 7464 7506 7510
subst 7469 7325 7464 7511 7461
subst 7330 7467 7465 7468 7512
subst 7466 7326 7465 7513 7461
= 7312 3372
= 7311 1
* 500 2334
* 391 1570
= 7518 1
* 5 4679
* 17 7327
= 7521 70
refl 7520
law 7523
subst 7522 4679 7338 7358 7524
* 7474 17
* 7476 1
* 17 4537
= 7527 7528
spec 5292 500 5293
spec 7529 17 7530
* 3962 17
* 7497 127
= 7533 2261
refl 7532
law 7535
subst 7534 3962 7474 7500 7536
= 1 7533
* 7497 1
* 391 70
= 7539 7540
spec 7384 5 7385
spec 7541 17 7542
subst 7538 7532 7517 7543 7536
subst 7519 7532 7526 7537 7544
subst 7519 7526 7520 7531 7545
subst 7519 7520 7464 7525 7546
= 7311 4537
refl 7318
law 7549
subst 7548 69 2334 4652 7550
subst 7516 7517 7464 7547 7551
refl 7319
law 7553
subst 7515 7318 7464 7552 7554
subst 7324 7467 7465 7468 7555
subst 7324 7465 7326 7514 7556
subst 7324 7326 7321 7463 7557
mp 7322 7323 7558
intro 7559
mp 7316 7317 7560
intro 7561
mp 7310 1984 7562
intro 7563
gen 7564
mp 1310 1984 7565
intro 7566
dne 7567
mp 7301 1984 7568
intro 7569
gen 7570
mp 1313 1984 7571
intro 7572
dne 7573
mp 7293 1984 7574
intro 7575
gen 7576
mp 1363 1984 7577
intro 7578
dne 7579
intro 7580
intro 7581
gen 7582
gen 7583
gen 7584
gen 7585
mp 1370 7285 7586
intro 7587
spec 5853 1 1984
= 1340 1338
spec 5841 5 1984
+ 142 3945
= 1 7592
refl 1338
law 7594
subst 7593 1338 1340 1984 7595
mp 7590 7591 7596
intro 7597
mp 5843 7589 7598
intro 7599
mp 5855 1984 7600
intro 7601
gen 7602
mp 1343 1984 7603
intro 7604
dne 7605
mp 5846 1984 7606
intro 7607
gen 7608
mp 1346 1984 7609
intro 7610
dne 7611
intro 7612
gen 7613
gen 7614
gen 7615
mp 1360 7588 7616
intro 7617
= 6992 7286
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
= 7177 7294
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
+ 391 5879
= 7633 7303
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
* 555 5
+ 506 7641
* 555 1
+ 500 7643
= 7642 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
* 506 148
+ 391 7652
= 7653 7303
imp 7654 89
all 7655
imp 7656 89
spec 7649 150 1984
* 391 150
+ 500 7659
* 391 25
+ 142 7661
= 7660 7662
spec 7655 25 1984
= 7653 1
+ 500 7327
+ 7666 5858
* 506 142
+ 391 7668
* 506 17
+ 7669 7670
= 7671 1
+ 255 7497
+ 7673 5858
+ 500 4501
+ 7675 7670
= 7676 1
+ 5859 7497
+ 500 7670
+ 7679 4501
= 7680 1
+ 7294 7497
+ 255 5879
+ 7683 4501
= 7684 1
+ 7476 142
+ 7355 7686
* 506 150
+ 255 7688
= 1 7689
= 7689 1
+ 7355 7476
+ 142 7692
* 5 506
* 127 506
+ 7694 7695
+ 255 7696
= 7697 1
+ 142 7476
+ 7355 7699
+ 255 7695
+ 7694 7701
+ 7694 1
= 7702 7703
spec 3374 7476 3375
refl 7700
law 7706
subst 7704 7699 7686 7705 7707
+ 255 7703
+ 7694 3372
= 7709 7710
spec 3387 7355 3388
spec 7711 7476 7712
subst 7698 7700 7687 7708 7713
= 7689 3372
= 7688 1
* 391 42
+ 5 127
* 506 7718
= 7719 1
+ 4537 7497
+ 5879 4501
= 7722 1
+ 7355 7497
+ 7694 4501
= 7725 7703
* 1 506
= 5881 7727
spec 66 391 1984
spec 7728 17 7729
refl 7724
law 7731
subst 7726 7497 7476 7730 7732
+ 1 4501
= 7722 7734
spec 7728 1 7729
refl 7721
law 7737
subst 7735 4537 7355 7736 7738
subst 7723 7724 7692 7733 7739
* 506 8
+ 5879 5881
= 7741 7742
* 555 8
+ 7641 7643
= 7744 7745
all 7746
spec 74 391 1984
spec 7747 1 7748
spec 7743 17 7749
subst 7720 7721 7692 7740 7750
= 7688 5881
spec 2239 1 2240
refl 7661
law 7754
subst 7752 25 42 7753 7755
subst 7716 7717 7692 7751 7756
refl 7662
law 7758
subst 7715 7661 7692 7757 7759
subst 7691 7693 7687 7714 7760
subst 7690 7662 7687 7761 7759
+ 7355 142
+ 7763 7476
+ 7694 255
+ 7765 7695
= 7766 1
+ 7765 1
= 7768 7710
* 17 555
+ 7770 5
+ 7771 1
+ 7770 8
= 7772 7773
all 7774
spec 23 7355 1984
spec 7775 142 7776
spec 7769 7476 7777
subst 7767 7700 7687 7708 7778
+ 7763 7497
+ 7765 4501
= 7781 7768
refl 7780
law 7783
subst 7782 7497 7476 7730 7784
= 7684 7734
= 7683 1
+ 142 7355
spec 3374 7355 3375
= 7683 3372
refl 7294
law 7791
subst 7790 4537 7355 7736 7792
subst 7787 7788 7763 7789 7793
refl 7682
law 7795
subst 7786 7294 7763 7794 7796
subst 7685 7780 7764 7785 7797
subst 7685 7764 7687 7779 7798
subst 7685 7687 7662 7762 7799
= 7680 7734
refl 7678
law 7802
subst 7801 5859 7294 1984 7803
subst 7681 7682 7662 7800 7804
+ 7476 255
+ 7364 7806
= 1 7680
+ 7364 255
+ 7809 7476
* 17 506
+ 7811 500
+ 7812 7695
= 7813 1
+ 255 7476
+ 7364 7815
+ 500 7695
+ 7811 7817
+ 7811 1
= 7818 7819
+ 1 500
= 3384 7821
spec 15 255 1984
spec 7822 7476 7823
refl 7816
law 7825
subst 7820 7815 7806 7824 7826
+ 7812 1
+ 7811 3384
= 7828 7829
* 127 555
+ 7831 5
+ 7832 1
+ 7831 8
= 7833 7834
all 7835
spec 23 7364 1984
spec 7836 255 7837
spec 7830 7476 7838
subst 7814 7816 7807 7827 7839
+ 7809 7497
+ 7812 4501
= 7842 7828
refl 7841
law 7844
subst 7843 7497 7476 7730 7845
= 7679 1
+ 255 7364
spec 7822 7364 7823
= 7679 3384
spec 7728 5 7729
refl 5859
law 7852
subst 7850 5858 7364 7851 7853
subst 7847 7848 7809 7849 7854
subst 7801 5859 7809 7855 7803
subst 7681 7841 7810 7846 7856
subst 7681 7810 7807 7840 7857
subst 7808 7678 7807 7858 7803
+ 7806 7364
+ 7695 500
+ 7861 7811
= 7862 1
+ 7476 7809
+ 7695 7819
+ 7695 1
+ 7811 7866
= 7865 7867
* 142 555
+ 7869 8
+ 7869 1
+ 5 7871
= 7870 7872
all 7873
spec 34 7476 1984
spec 7874 7364 7875
spec 7868 255 7876
+ 7476 7848
+ 500 7811
+ 7695 7879
= 7880 7866
refl 7878
law 7882
subst 7881 7848 7809 7849 7883
+ 7861 1
+ 7695 3384
= 7885 7886
+ 7869 5
+ 7888 1
= 7889 7870
all 7890
spec 23 7476 1984
spec 7891 255 7892
spec 7887 7364 7893
subst 7863 7878 7864 7884 7894
subst 7863 7864 7807 7877 7895
+ 7806 5858
+ 7861 7670
= 7898 7885
refl 7897
law 7900
subst 7899 5858 7364 7851 7901
+ 1 7670
= 7676 7903
= 7675 1
= 7675 3384
refl 7673
law 7907
subst 7906 7497 7476 7730 7908
subst 7905 7815 7806 7824 7909
refl 7674
law 7911
subst 7904 7673 7806 7910 7912
subst 7677 7897 7860 7902 7913
subst 7677 7860 7807 7896 7914
subst 7677 7807 7678 7859 7915
subst 7677 7678 7662 7805 7916
= 7671 7903
refl 7667
law 7919
subst 7918 7666 7673 1984 7920
subst 7672 7674 7662 7917 7921
+ 7405 500
+ 7364 7923
= 1 7671
+ 7923 7364
* 142 506
+ 7927 391
+ 7928 7811
= 7929 1
+ 7364 500
+ 7405 7931
+ 7927 7819
+ 7927 1
+ 7811 7934
= 7933 7935
* 255 555
+ 7937 8
+ 7937 1
+ 5 7939
= 7938 7940
all 7941
spec 34 7405 1984
spec 7942 7364 7943
spec 7936 500 7944
+ 500 7364
+ 7405 7946
+ 391 7811
+ 7927 7948
= 7949 7934
+ 391 1
+ 1 391
= 7951 7952
spec 15 500 1984
spec 7953 7364 7954
refl 7947
law 7956
subst 7950 7946 7931 7955 7957
+ 7928 1
+ 7927 7951
= 7959 7960
+ 7937 5
+ 7962 1
= 7963 7938
all 7964
spec 23 7405 1984
spec 7965 500 7966
spec 7961 7364 7967
subst 7930 7947 7932 7958 7968
subst 7930 7932 7924 7945 7969
+ 7923 5858
+ 7928 7670
= 7972 7959
refl 7971
law 7974
subst 7973 5858 7364 7851 7975
= 7669 1
+ 500 7405
spec 7953 7405 7954
= 7669 7951
spec 7728 127 7729
refl 7666
law 7982
subst 7980 7327 7405 7981 7983
subst 7977 7978 7923 7979 7984
subst 7918 7666 7923 7985 7920
subst 7672 7971 7926 7976 7986
subst 7672 7926 7924 7970 7987
subst 7925 7667 7924 7988 7920
+ 7364 7405
+ 500 7990
+ 7811 7927
+ 391 7992
= 7993 1
+ 7364 7978
+ 391 7927
+ 7811 7996
= 7997 7819
refl 7995
law 7999
subst 7998 7978 7923 7979 8000
+ 391 7819
+ 7811 7951
= 8002 8003
+ 506 8
+ 506 1
+ 5 8006
= 8005 8007
all 8008
spec 34 500 1984
spec 8009 7364 8010
spec 8004 7405 8011
subst 7994 7995 7924 8001 8012
= 7653 7951
= 7652 1
* 391 7718
* 506 3359
= 8017 1
+ 5858 7327
+ 7670 7668
= 8020 1
+ 7364 7327
+ 7811 7668
= 8023 7819
refl 8022
law 8025
subst 8024 7327 7405 7981 8026
+ 1 7668
= 8020 8028
refl 8019
law 8030
subst 8029 5858 7364 7851 8031
subst 8021 8022 7990 8027 8032
* 506 25
+ 7670 5881
= 8034 8035
spec 7747 5 7748
spec 8036 127 8037
subst 8018 8019 7990 8033 8038
= 7652 5881
spec 3690 5 3691
refl 7659
law 8042
subst 8040 150 7718 8041 8043
subst 8015 8016 7990 8039 8044
refl 7660
law 8046
subst 8014 7659 7990 8045 8047
subst 7665 7991 7924 8013 8048
subst 7665 7924 7667 7989 8049
subst 7665 7667 7662 7922 8050
mp 7663 7664 8051
intro 8052
mp 7657 7658 8053
intro 8054
mp 7651 1984 8055
intro 8056
gen 8057
mp 7297 1984 8058
intro 8059
dne 8060
mp 7640 1984 8061
intro 8062
gen 8063
mp 7300 1984 8064
intro 8065
dne 8066
mp 7632 1984 8067
intro 8068
gen 8069
mp 1310 1984 8070
intro 8071
dne 8072
mp 7625 1984 8073
intro 8074
gen 8075
mp 1313 1984 8076
intro 8077
dne 8078
intro 8079
intro 8080
gen 8081
gen 8082
gen 8083
gen 8084
mp 1336 7618 8085
intro 8086
+ 127 161
= 1339 8088
imp 8089 89
all 8090
imp 8091 89
= 1339 161
imp 8093 89
all 8094
imp 8095 89
= 1306 3445
imp 8097 89
all 8098
imp 8099 89
imp 8100 4530
imp 5056 8101
= 3963 5
imp 8103 89
all 8104
imp 8105 89
= 3963 18
imp 8107 89
all 8108
imp 8109 89
imp 8110 4408
imp 8106 8111
all 8112
spec 1290 127 1984
spec 8113 17 8114
spec 8102 163 8115
= 163 163
spec 8094 5 1984
refl 163
law 8119
mp 8117 8118 8120
intro 8121
mp 8096 8116 8122
= 701 1292
spec 8090 1 1984
= 1337 1
= 1 8088
refl 1292
law 8128
subst 8127 1292 1293 1984 8129
+ 0 1337
= 1 8131
= 8131 1
+ 0 2261
spec 3 2261 1984
= 8131 2
refl 1293
law 8137
subst 8136 701 2261 5400 8138
subst 8133 8134 2261 8135 8139
subst 8132 1293 2261 8140 8138
subst 8126 2261 1293 8141 5400
subst 8126 1293 1292 8130 8142
mp 8124 8125 8143
intro 8144
mp 8092 8123 8145
mp 1364 1984 8146
intro 8147
gen 8148
mp 1296 1984 8149
intro 8150
dne 8151
mp 705 1984 8152
intro 8153
gen 8154
mp 1299 1984 8155
intro 8156
dne 8157
intro 8158
gen 8159
gen 8160
mp 1303 8087 8161
intro 8162
+ 5 17
= 701 8164
imp 8165 89
all 8166
imp 8167 89
= 1339 18
imp 8169 89
all 8170
imp 8171 89
imp 8172 1950
imp 4640 8173
= 1306 18
imp 8175 89
all 8176
imp 8177 89
imp 8178 5056
imp 4614 8179
all 8180
spec 1285 17 1984
spec 8181 1 8182
spec 8174 5 8183
mp 1171 8184 1984
spec 2344 1 2345
subst 1950 8 13 8186 1984
mp 8168 8185 8187
intro 8188
intro 8189
gen 8190
gen 8191
gen 8192
mp 1291 8163 8193
intro 8194
= 1306 127
imp 8196 89
all 8197
imp 8198 89
+ 2686 1
= 8200 142
imp 8201 89
all 8202
imp 8203 89
spec 102 142 1984
subst 8106 0 17 6874 8205
intro 8206
= 128 0
imp 8208 89
all 8209
imp 8210 89
spec 1190 17 1984
+ 127 142
+ 8213 1
+ 0 142
= 8214 8215
imp 8216 89
all 8217
imp 8218 89
+ 0 5
= 3446 8220
imp 8221 89
all 8222
imp 8223 89
= 143 0
imp 8225 89
all 8226
imp 8227 89
imp 8224 8228
+ 856 1
= 8230 18
imp 8231 89
all 8232
imp 8233 89
= 3372 17
imp 8235 89
all 8236
imp 8237 89
imp 8234 8238
all 8239
spec 181 17 1984
spec 8240 0 8241
spec 8229 127 8242
= 8200 8215
imp 8244 89
all 8245
imp 8246 89
= 8214 2686
imp 8248 89
all 8249
imp 8250 89
+ 142 255
+ 8252 1
+ 255 142
= 8253 8254
imp 8255 89
all 8256
imp 8257 89
+ 8254 1
= 8259 5
imp 8260 89
all 8261
imp 8262 89
= 8253 5
imp 8264 89
all 8265
imp 8266 89
imp 8263 8267
imp 8258 8268
+ 0 127
+ 255 500
+ 8271 1
= 8272 17
imp 8273 89
all 8274
imp 8275 89
= 8272 5
imp 8277 89
all 8278
imp 8279 89
imp 123 8280
imp 8276 8281
all 8282
+ 17 127
spec 140 8284 1984
spec 8283 1691 8285
spec 8269 8270 8286
= 8284 1691
= 8213 1
imp 8289 8267
spec 125 8284 1984
spec 8290 1691 8291
= 1 2686
spec 3690 17 3691
refl 1691
law 8295
subst 8293 1691 8284 8294 8296
mp 8288 8292 8297
mp 8251 8287 8298
= 143 8215
imp 8300 89
all 8301
imp 8302 89
= 8259 255
imp 8304 89
all 8305
imp 8306 89
= 3372 5
imp 8308 89
all 8309
imp 8310 89
imp 8311 8263
imp 8307 8312
+ 500 255
+ 8314 1
= 8315 17
imp 8316 89
all 8317
imp 8318 89
= 8315 5
imp 8320 89
all 8321
imp 8322 89
imp 123 8323
imp 8319 8324
all 8325
spec 140 1691 1984
spec 8326 127 8327
spec 8313 8270 8328
mp 8204 8329 1984
= 127 8270
= 142 1
imp 8332 8311
spec 125 127 1984
spec 8333 8270 8334
= 1 8215
spec 3 127 1984
refl 8270
law 8338
subst 8336 8270 127 8337 8339
mp 8331 8335 8340
mp 8303 8330 8341
mp 8247 8299 8342
mp 8219 8243 8343
mp 8211 8212 8344
mp 1216 8207 8345
intro 8346
= 6287 142
imp 8348 89
all 8349
imp 8350 89
= 8200 1304
imp 8352 89
all 8353
imp 8354 89
= 8259 4679
imp 8356 89
all 8357
imp 8358 89
+ 4679 1
= 8360 5
imp 8361 89
all 8362
imp 8363 89
imp 8364 8263
imp 8359 8365
spec 8326 1339 8327
spec 8366 127 8367
= 1691 1339
= 2686 1
imp 8370 8263
spec 125 1691 1984
spec 8371 1339 8372
= 1 1304
refl 1339
law 8375
subst 8374 1339 1691 1984 8376
mp 8369 8373 8377
mp 8355 8368 8378
= 6074 142
imp 8380 89
all 8381
imp 8382 89
= 6287 3945
imp 8384 89
all 8385
imp 8386 89
* 500 127
= 8360 8388
imp 8389 89
all 8390
imp 8391 89
+ 8388 1
= 8393 5
imp 8394 89
all 8395
imp 8396 89
imp 8397 8364
imp 8392 8398
+ 7327 1
= 8400 17
imp 8401 89
all 8402
imp 8403 89
= 8400 5
imp 8405 89
all 8406
imp 8407 89
imp 123 8408
imp 8404 8409
all 8410
spec 140 1339 1984
spec 8411 1337 8412
spec 8399 127 8413
= 3372 255
imp 8415 89
all 8416
imp 8417 89
= 3384 500
imp 8419 89
all 8420
imp 8421 89
= 8360 3962
imp 8423 89
all 8424
imp 8425 89
imp 123 8426
imp 8422 8427
= 7951 391
imp 8429 89
all 8430
imp 8431 89
+ 7497 1
= 8433 5858
imp 8434 89
all 8435
imp 8436 89
imp 123 8437
imp 8432 8438
all 8439
= 8006 127
imp 8441 89
all 8442
imp 8443 89
+ 7670 1
= 8445 163
imp 8446 89
all 8447
imp 8448 89
imp 123 8449
imp 8444 8450
all 8451
all 8452
spec 172 142 1984
spec 8453 142 8454
spec 8440 1 8455
spec 8428 5 8456
spec 107 142 1984
mp 8418 8457 8458
imp 735 727
spec 221 5 1984
spec 8460 1 8461
mp 215 8462 1984
mp 219 8459 8463
mp 8387 8414 8464
= 1337 127
= 3945 1
imp 8467 8397
spec 125 1337 1984
spec 8468 127 8469
mp 8466 8470 1984
mp 8383 8465 8471
mp 8351 8379 8472
mp 8204 8347 8473
mp 8199 1984 8474
intro 8475
= 3963 142
imp 8477 89
all 8478
imp 8479 89
spec 8478 1 1984
= 5839 2686
+ 1 3962
= 8483 3689
= 3962 142
imp 8484 8485
+ 1 7497
= 8487 13
= 7497 5
imp 8488 8489
all 8490
spec 46 1306 1984
spec 8491 127 8492
spec 8486 142 8493
= 6992 1
+ 8388 3962
= 8496 1
* 500 150
= 8498 1
= 8498 3963
refl 3958
law 8501
subst 8500 25 5 1984 8502
subst 8499 1304 2686 1984 8503
= 1 8498
* 500 128
+ 8388 3963
= 8506 8507
* 391 8
+ 5858 4537
= 8509 8510
all 8511
spec 74 255 1984
spec 8512 17 8513
spec 8508 1 8514
subst 8505 3958 3959 8515 8502
subst 8497 3958 2686 8504 8516
= 6992 8483
= 1 8388
refl 3945
law 8520
subst 8519 3945 142 1984 8521
refl 5839
law 8523
subst 8518 142 3945 8522 8524
subst 8495 3959 2686 8517 8525
mp 8482 8494 8526
mp 8196 8481 8527
intro 8528
mp 8480 1984 8529
intro 8530
gen 8531
mp 122 1984 8532
intro 8533
dne 8534
mp 8199 1984 8535
intro 8536
mp 215 8476 8537
intro 8538
dne 8539
mp 8199 1984 8540
intro 8541
gen 8542
mp 3930 1984 8543
intro 8544
dne 8545
mp 4640 1984 8546
intro 8547
gen 8548
mp 704 1984 8549
intro 8550
dne 8551
intro 8552
intro 8553
gen 8554
gen 8555
gen 8556
mp 1286 8195 8557
intro 8558
mp 1261 1984 1984
intro 8560
intro 8561
mp 1263 1984 8562
intro 8563
dne 8564
mp 731 1984 1984
intro 8566
intro 8567
mp 1260 8565 8568
intro 8569
dne 8570
mp 731 1984 8571
mp 1263 1984 7043
intro 8573
dne 8574
mp 399 1984 8575
imp 606 399
imp 602 8577
all 8578
imp 8579 89
imp 4699 8580
imp 8581 89
imp 8582 89
imp 3890 8583
mp 8582 1984 1984
intro 8585
intro 8586
mp 8584 1984 8587
intro 8588
dne 8589
mp 8579 1984 1984
intro 8591
intro 8592
mp 8581 8590 8593
intro 8594
dne 8595
spec 8578 1 8596
mp 606 8597 1984
mp 399 8598 1984
intro 8599
intro 8600
gen 8601
mp 1267 8576 8602
intro 8603
mp 1270 8572 8604
intro 8605
intro 8606
gen 8607
gen 8608
gen 8609
mp 1277 8559 8610
intro 8611
imp 1230 89
all 8613
imp 8614 89
imp 6066 89
all 8616
imp 8617 89
spec 8616 1 1984
imp 1406 6066
imp 1447 6098
all 8621
imp 6192 6125
all 8623
all 8624
spec 1234 127 1984
spec 8625 17 8626
spec 8622 5 8627
spec 8620 1 8628
mp 1206 8629 1984
mp 1230 8619 8630
intro 8631
mp 8618 1984 8632
intro 8633
gen 8634
mp 1208 1984 8635
intro 8636
dne 8637
mp 8615 1984 8638
intro 8639
gen 8640
mp 1211 6772 8641
intro 8642
dne 8643
mp 1253 1984 8644
intro 8645
= 5 5
imp 206 8647
+ 59 17
= 8649 17
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 201 8654
imp 8655 89
imp 692 8656
imp 8657 89
imp 8648 8658
imp 8659 89
spec 1251 5 1984
intro 3326
mp 8648 1984 8662
mp 8657 8663 6841
intro 8664
mp 8660 8661 8665
intro 8666
mp 1253 1984 8667
intro 8668
mp 207 8646 8669
intro 8670
dne 8671
gen 8672
gen 8673
mp 1255 8612 8674
intro 8675
mp 1218 1984 6878
mp 819 1984 6869
spec 1221 5 1984
mp 1205 1984 6207
intro 8680
dne 8681
mp 1203 8679 8682
intro 8683
mp 1223 8678 8684
intro 8685
intro 8686
mp 1227 8677 8687
intro 8688
intro 8689
gen 8690
gen 8691
gen 8692
gen 8693
mp 1235 8676 8694
intro 8695
spec 746 1 1984
mp 692 8697 1984
imp 5974 89
all 8699
imp 8700 89
imp 5987 89
all 8702
imp 8703 89
subst 1237 5 208 1984 3326
= 7 183
imp 8706 89
all 8707
imp 8708 89
+ 6566 5
= 8710 142
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8709 8715
imp 8716 89
imp 8717 89
all 8718
spec 487 1 1984
spec 486 17 8720
+ 2137 1
= 8722 255
imp 8723 89
imp 5594 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
= 7 256
imp 8733 89
all 8734
imp 8735 89
+ 261 1
= 8737 500
imp 8738 89
imp 8736 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
spec 8745 1 1984
imp 280 8712
imp 8749 89
spec 8727 5 1984
mp 280 1984 1984
mp 8711 8752 1984
intro 8753
mp 8750 8751 8754
intro 8755
mp 8729 8748 8756
intro 8757
mp 8747 1984 8758
intro 8759
gen 8760
mp 8713 1984 8761
intro 8762
dne 8763
intro 8764
mp 8714 1984 1984
intro 8766
intro 8767
mp 8716 1984 8768
intro 8769
dne 8770
mp 8714 8765 8771
intro 8772
mp 8709 1984 1984
intro 8774
intro 8775
mp 8716 1984 8776
intro 8777
dne 8778
mp 8709 8773 8779
intro 8780
mp 8717 8781 1984
mp 8732 1984 8782
intro 8783
gen 8784
mp 8719 8721 8785
intro 8786
dne 8787
subst 8704 208 5 8705 8788
mp 8701 1984 8789
intro 8790
gen 8791
mp 211 8698 8792
intro 8793
dne 8794
intro 8795
gen 8796
gen 8797
mp 1215 8696 8798
intro 8799
mp 102 1984 5229
spec 92 1 1984
mp 92 1984 8802
intro 1984
intro 8804
gen 8805
mp 1194 8803 8806
intro 8807
mp 1197 8801 8808
intro 8809
gen 8810
mp 1201 8800 8811
intro 8812
spec 229 1 1984
spec 228 0 8814
mp 1189 8815 1984
mp 112 8816 6766
intro 8817
gen 8818
mp 1191 8813 8819
intro 8820
imp 5056 1167
imp 6991 8822
spec 1175 1 1984
spec 1174 127 8824
spec 8823 17 8825
mp 606 8826 1984
mp 1364 8827 1984
mp 399 3908 8828
mp 731 8829 1984
intro 8830
intro 8831
gen 8832
intro 8833
intro 8834
gen 8835
gen 8836
gen 8837
mp 1186 8821 8838
intro 8839
= 5405 17
spec 8197 59 1984
* 255 69
= 8843 1
* 3945 5
= 8845 1
= 8845 64
refl 5157
law 8848
subst 8847 1337 127 1984 8849
subst 8846 701 17 1984 8850
= 1 8845
* 255 70
= 5112 8853
* 3962 1
* 500 59
= 8855 8856
all 8857
spec 86 142 1984
spec 8858 5 8859
spec 8854 1 8860
subst 8852 5157 5405 8861 8849
subst 8844 5157 17 8851 8862
mp 8841 8842 8863
intro 8864
mp 8199 1984 8865
intro 8866
gen 8867
mp 704 1984 8868
intro 8869
dne 8870
mp 4640 1984 8871
intro 8872
gen 8873
mp 704 1984 8874
intro 8875
dne 8876
intro 8877
intro 8878
gen 8879
gen 8880
gen 8881
mp 1176 8840 8882
intro 8883
+ 523 1
= 8885 1125
imp 8886 89
all 8887
imp 8888 89
+ 1130 253
= 17 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8889 8895
imp 8896 89
imp 8897 89
imp 1122 8898
imp 8899 89
imp 8900 89
imp 386 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
= 254 3125
imp 8910 89
all 8911
imp 8912 89
+ 3130 142
= 17 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 8913 8919
imp 8920 89
imp 8921 89
imp 4197 8922
imp 8923 89
imp 8924 89
imp 386 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 4208 119
imp 8933 8934
= 254 3220
imp 8936 89
all 8937
imp 8938 89
+ 3225 142
= 17 8940
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8939 8945
imp 8946 89
imp 8947 89
imp 4235 8948
imp 8949 89
imp 8950 89
imp 386 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 4246 119
imp 8959 8960
all 8961
imp 4260 587
imp 8963 89
imp 8964 89
imp 386 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 119
imp 4271 8974
all 8975
all 8976
spec 654 127 1984
spec 8977 183 8978
spec 8962 1 8979
spec 8935 6 8980
mp 1150 8981 1984
imp 4197 4455
imp 8983 89
imp 8984 89
imp 386 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 4210 8993
imp 4572 8994
imp 505 2551
all 8996
all 8997
imp 8998 1093
imp 8999 89
imp 9000 89
imp 386 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 403 9009
imp 2565 9010
all 9011
spec 1108 127 1984
spec 9012 17 9013
spec 8995 5 9014
mp 649 9015 1984
mp 609 9016 1984
mp 8909 8982 9017
intro 9018
mp 1152 1984 9019
spec 8935 5 8980
mp 1150 9021 1984
imp 4212 4208
imp 4572 9023
imp 8998 539
imp 9025 89
imp 9026 89
imp 386 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 423 9035
imp 2565 9036
all 9037
spec 1077 127 1984
spec 9038 17 9039
spec 9024 5 9040
mp 649 9041 1984
mp 611 9042 1984
mp 4180 9022 9043
intro 9044
mp 1154 9020 9045
intro 9046
intro 9047
intro 9048
gen 9049
gen 9050
gen 9051
gen 9052
mp 1163 8884 9053
intro 9054
imp 550 89
all 9056
imp 9057 89
imp 1112 9058
all 9059
imp 468 89
all 9061
imp 9062 89
ind 1112
spec 9061 0 1984
spec 683 1 1984
mp 683 9065 9066
intro 9067
mp 9063 9064 9068
imp 1150 89
all 9070
imp 9071 89
spec 9070 1 1984
imp 611 1150
imp 598 9074
imp 505 2437
all 9076
all 9077
imp 9078 539
imp 9079 89
imp 9080 89
imp 386 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 663 9089
imp 2451 9090
all 9091
spec 1077 17 1984
spec 9092 5 9093
spec 9075 1 9094
mp 1070 9095 1984
mp 1073 9096 1984
mp 550 9073 9097
intro 9098
mp 9072 1984 9099
intro 9100
spec 9070 208 1984
= 1080 1125
imp 9103 89
all 9104
imp 9105 89
+ 1130 276
= 17 9107
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 9106 9112
imp 9113 89
imp 9114 89
imp 1122 9115
imp 9116 89
imp 9117 89
imp 386 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 609 9126
imp 598 9127
imp 9078 1093
imp 9129 89
imp 9130 89
imp 386 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 661 9139
imp 2451 9140
all 9141
spec 1108 17 1984
spec 9142 5 9143
spec 9128 1 9144
mp 1070 9145 1984
mp 1072 9146 1984
mp 1104 9102 9147
intro 9148
mp 9072 1984 9149
intro 9150
mp 1073 9101 9151
intro 9152
dne 9153
mp 9072 1984 9154
intro 9155
gen 9156
mp 1111 1984 9157
intro 9158
dne 9159
intro 9160
gen 9161
mp 9060 9069 9162
gen 9163
mp 1114 9055 9164
intro 9165
+ 1123 1
= 9167 3125
imp 9168 89
all 9169
imp 9170 89
+ 3130 256
= 17 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9171 9177
imp 9178 89
imp 9179 89
imp 4197 9180
imp 9181 89
imp 9182 89
imp 386 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
= 7 781
imp 9192 89
all 9193
imp 9194 89
* 1 781
+ 9196 5
= 500 9197
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9195 9202
imp 9203 89
imp 9204 322
imp 3119 9205
all 9206
all 9207
imp 9208 89
imp 9179 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 903 322
imp 3214 9217
all 9218
all 9219
imp 9220 89
imp 3233 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
= 555 991
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 989 9234
imp 9235 89
imp 9236 322
imp 983 9237
all 9238
all 9239
imp 9240 89
imp 979 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
all 9249
all 9250
spec 1014 5 1984
spec 9251 1 9252
spec 1012 276 9253
spec 9229 183 9254
+ 3123 1
= 9256 3220
imp 9257 89
all 9258
imp 9259 89
+ 3225 501
= 17 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9260 9266
imp 9267 89
imp 9268 89
imp 4235 9269
imp 9270 89
imp 9271 89
imp 386 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
s 1916
= 184 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 3179
all 9286
all 9287
+ 3218 1
s 3018
* 9290 5
s 9291
= 9289 9292
imp 9293 89
all 9294
imp 9295 89
* 1 9292
+ 9297 1115
= 17 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 9296 9303
imp 9304 89
imp 9305 89
imp 9288 9306
imp 9307 89
imp 9308 89
imp 386 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 510 4676
all 9318
imp 9319 9179
imp 9319 89
= 6573 3125
imp 9322 89
all 9323
imp 9324 89
+ 3130 255
= 17 9326
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
imp 9325 9331
imp 9332 89
imp 9321 9333
imp 9334 89
imp 9320 9335
imp 9336 89
= 127 379
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 377 9342
imp 9343 89
= 255 315
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 313 9349
imp 9350 89
= 255 414
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 412 9356
imp 9357 89
imp 2544 9358
= 255 428
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 427 9364
imp 9365 89
imp 2546 9366
imp 9367 89
imp 9359 9368
imp 9369 89
imp 9351 9370
imp 3214 9371
all 9372
all 9373
= 127 9261
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9260 9379
imp 9380 89
imp 9381 89
imp 9374 9382
imp 9383 89
imp 9384 89
imp 9344 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
spec 9315 5 1984
spec 9388 1 1984
s 2244
= 371 9393
imp 9394 89
all 9395
imp 9396 89
* 1 9393
+ 9398 0
= 142 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 9397 9404
imp 9405 89
= 371 501
imp 9407 89
all 9408
imp 9409 89
= 371 1115
imp 9411 89
all 9412
imp 9413 89
* 51 142
s 9415
= 7 9416
imp 9417 89
all 9418
imp 9419 89
* 1 9416
+ 9421 5
= 255 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9420 9427
imp 9428 89
s 2242
= 7 9430
imp 9431 89
all 9432
imp 9433 89
* 1 9430
+ 9435 5
= 127 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9434 9441
imp 9442 89
imp 9429 9443
imp 9414 9444
spec 9207 0 1984
spec 9445 0 9446
spec 475 255 1984
mp 9410 9447 9448
mp 9406 9449 1984
mp 386 1984 9450
= 5 391
imp 9452 89
* 406 255
s 9454
= 405 9455
imp 9456 89
all 9457
imp 9458 89
* 1 9455
+ 9460 6
= 500 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9459 9466
imp 9467 89
+ 406 1
= 9469 3018
imp 9470 89
all 9471
imp 9472 89
= 1080 3210
imp 9474 89
all 9475
imp 9476 89
* 1079 500
s 9478
= 7 9479
imp 9480 89
all 9481
imp 9482 89
* 1 9479
+ 9484 5
= 391 9485
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
imp 9483 9490
imp 9491 89
* 1079 142
s 9493
= 7 9494
imp 9495 89
all 9496
imp 9497 89
* 1 9494
+ 9499 5
= 255 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9498 9505
imp 9506 89
imp 9492 9507
imp 9477 9508
imp 998 9204
imp 9285 9510
all 9511
spec 9512 6 1984
spec 9509 208 9513
= 1080 6
imp 9515 89
all 9516
imp 9517 89
imp 5610 9518
spec 190 6 1984
spec 9519 391 9520
mp 2508 9521 1984
mp 9473 9514 9522
imp 2430 9468
= 7 9455
imp 9525 89
all 9526
imp 9527 89
+ 9460 5
= 500 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9528 9534
imp 9535 89
imp 2432 9536
imp 9537 89
imp 9524 9538
* 276 500
s 9540
= 7 9541
imp 9542 89
all 9543
imp 9544 89
* 1 9541
+ 9546 5
= 391 9547
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
imp 9545 9552
imp 9553 89
imp 2542 607
all 9555
= 405 9479
imp 9557 89
all 9558
imp 9559 89
+ 9484 6
= 391 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9560 9566
imp 9567 89
imp 9556 9568
imp 9556 89
imp 9570 9492
imp 9571 89
imp 9569 9572
imp 9573 89
imp 9554 9574
imp 6350 9575
= 184 1916
imp 9577 89
all 9578
imp 9579 89
* 406 391
s 9581
= 405 9582
imp 9583 89
all 9584
imp 9585 89
* 1 9582
+ 9587 6
= 506 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9586 9593
imp 9594 89
imp 3172 9595
= 7 9582
imp 9597 89
all 9598
imp 9599 89
+ 9587 5
= 506 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
imp 3174 9608
imp 9609 89
imp 9596 9610
imp 9611 89
imp 998 9612
imp 9580 9613
all 9614
spec 9615 5 1984
spec 9576 1 9616
mp 2508 9617 1984
all 9512
s 1951
= 184 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 1031
all 9625
all 9626
= 444 3210
imp 9628 89
all 9629
imp 9630 89
imp 363 9554
imp 9631 9632
imp 9627 9633
s 3166
= 184 9635
imp 9636 89
all 9637
imp 9638 89
* 183 555
s 9640
= 7 9641
imp 9642 89
all 9643
imp 9644 89
* 1 9641
+ 9646 5
= 1916 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 9645 9652
imp 9653 89
imp 9654 998
imp 9639 9655
all 9656
all 9657
imp 9204 998
imp 9285 9659
imp 9658 9660
all 9661
* 183 1916
s 9663
= 7 9664
imp 9665 89
all 9666
imp 9667 89
* 1 9664
+ 9669 5
= 1951 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9668 9675
imp 9676 89
imp 9677 1030
imp 888 9678
all 9679
all 9680
imp 903 1030
imp 1038 9682
imp 9681 9683
all 9684
all 9685
* 183 1951
s 9687
= 7 9688
imp 9689 89
all 9690
imp 9691 89
* 1 9688
+ 9693 5
= 3166 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9692 9699
imp 9700 89
= 1916 896
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 894 9706
imp 9707 89
imp 9701 9708
imp 888 9709
all 9710
all 9711
= 506 944
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 942 9717
imp 9718 89
imp 9719 9654
imp 1038 9720
imp 9712 9721
all 9722
all 9723
all 9724
* 183 3166
s 9726
= 7 9727
imp 9728 89
all 9729
imp 9730 89
* 1 9727
+ 9732 5
= 3258 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9731 9738
imp 9739 89
imp 9740 903
imp 888 9741
all 9742
all 9743
imp 1045 9677
imp 1038 9745
imp 9744 9746
all 9747
all 9748
all 9749
all 9750
v n14
= 9752 1023
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 1021 9757
imp 9758 89
imp 9759 903
imp 888 9760
all 9761
all 9762
= 3166 896
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 894 9768
imp 9769 89
imp 1045 9770
imp 1038 9771
imp 9763 9772
all 9773
all 9774
all 9775
all 9776
all 9777
spec 1054 255 1984
spec 9778 142 9779
spec 9751 127 9780
spec 9725 17 9781
spec 9686 1115 9782
spec 9662 5 9783
spec 9634 1 9784
mp 9619 9785 1984
mp 3119 9786 1984
mp 322 9787 1984
mp 9204 9618 9788
mp 9524 1984 1984
intro 9790
intro 9791
mp 9539 9789 9792
intro 9793
dne 9794
mp 2430 9795 1984
mp 9468 9523 9796
intro 9797
mp 2431 1984 9798
spec 9509 1 9513
mp 9473 9800 9522
mp 9537 1984 1984
intro 9802
intro 9803
mp 9539 9789 9804
intro 9805
dne 9806
mp 2432 9807 1984
mp 9536 9801 9808
intro 9809
mp 2433 9799 9810
intro 9811
intro 9812
= 25 506
imp 9814 89
all 9815
imp 9816 89
imp 1450 5610
imp 136 9818
spec 225 5 1984
spec 9819 391 9820
= 444 6
imp 9822 89
all 9823
imp 9824 89
imp 9825 136
spec 715 5 1984
spec 9826 391 9827
mp 3119 9828 1984
mp 9817 9821 9829
mp 9453 9830 1984
mp 2508 9813 9831
mp 2436 1984 9832
intro 9833
imp 2542 1177
all 9835
* 404 142
s 9837
= 9469 9838
imp 9839 89
all 9840
imp 9841 89
* 1 9838
+ 9843 183
= 255 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9842 9849
imp 9850 89
imp 9836 9851
imp 9836 89
= 184 9838
imp 9854 89
all 9855
imp 9856 89
+ 9843 17
= 255 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9857 9863
imp 9864 89
imp 9853 9865
imp 9866 89
imp 9852 9867
imp 9868 89
subst 1237 5 391 1984 3326
imp 2428 400
imp 2542 9871
all 9872
s 3210
* 9874 142
s 9875
= 405 9876
imp 9877 89
all 9878
imp 9879 89
* 1 9876
+ 9881 6
= 255 9882
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 9880 9887
imp 9888 89
imp 9873 9889
imp 9873 89
= 7 9876
imp 9892 89
all 9893
imp 9894 89
+ 9881 5
= 255 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9895 9901
imp 9902 89
imp 9891 9903
imp 9904 89
imp 9890 9905
imp 9906 89
* 3018 127
s 9908
= 7 9909
imp 9910 89
all 9911
imp 9912 89
* 1 9909
+ 9914 5
= 142 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9913 9920
imp 9921 89
= 6638 9909
imp 9923 89
all 9924
imp 9925 89
+ 9914 391
= 142 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9926 9932
imp 9933 89
+ 3018 1
* 3210 142
s 9936
= 9935 9937
imp 9938 89
all 9939
imp 9940 89
* 1 9937
+ 9942 506
= 255 9943
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 9941 9948
imp 9949 89
= 7 9937
imp 9951 89
all 9952
imp 9953 89
+ 9942 5
= 255 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9954 9960
imp 9961 89
imp 9962 6669
imp 9950 9963
* 9281 255
s 9965
= 184 9966
imp 9967 89
all 9968
imp 9969 89
* 1 9966
+ 9971 17
= 500 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9970 9977
imp 9978 89
= 7 9966
imp 9980 89
all 9981
imp 9982 89
+ 9971 5
= 500 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 9983 9989
imp 9990 89
imp 9991 119
imp 9979 9992
all 9993
= 184 9541
imp 9995 89
all 9996
imp 9997 89
+ 9546 17
= 391 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 9998 10004
imp 10005 89
imp 9554 119
imp 10006 10007
all 10008
all 10009
= 506 344
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 342 10015
imp 10016 89
= 506 356
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 355 10022
imp 10023 89
imp 10024 119
imp 10017 10025
all 10026
all 10027
all 10028
spec 369 127 1984
spec 10029 17 10030
spec 10010 391 10031
spec 9994 500 10032
spec 9964 1 10033
* 3018 255
s 10035
= 6638 10036
imp 10037 89
all 10038
imp 10039 89
* 1 10036
+ 10041 391
= 500 10042
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 10040 10047
imp 10048 89
= 9935 3018
imp 10050 89
all 10051
imp 10052 89
+ 3210 1
= 10054 3210
imp 10055 89
all 10056
imp 10057 89
* 3210 500
s 10059
= 7 10060
imp 10061 89
all 10062
imp 10063 89
* 1 10060
+ 10065 5
= 391 10066
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 10064 10071
imp 10072 89
imp 10073 9962
imp 10058 10074
spec 9512 391 1984
spec 10075 500 10076
spec 107 1115 1984
mp 10053 10077 10078
mp 10049 10079 1984
mp 9934 10034 10080
= 184 821
imp 10082 89
all 10083
imp 10084 89
* 1 821
+ 10086 17
= 255 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10085 10092
imp 10093 89
subst 10094 5 391 1984 1984
mp 9922 10081 10095
subst 9907 500 1 10096 1984
subst 9869 391 5 9870 10097
mp 2436 1984 10098
intro 10099
mp 9453 9834 10100
intro 10101
dne 10102
intro 10103
intro 10104
gen 10105
gen 10106
mp 4197 1984 10107
mp 9179 10108 1984
intro 10109
mp 9182 9451 10110
intro 10111
mp 9185 9392 10112
intro 10113
mp 9390 9391 10114
intro 10115
intro 10116
mp 9320 1984 8804
mp 9319 1984 1984
intro 10119
dne 10120
intro 10121
mp 9334 10118 10122
intro 10123
mp 9337 10117 10124
intro 10125
mp 9208 1984 1984
intro 10127
intro 10128
mp 9210 1984 10129
intro 10130
dne 10131
mp 9208 10126 10132
intro 10133
mp 9179 1984 1984
intro 10135
intro 10136
mp 9210 1984 10137
intro 10138
dne 10139
mp 9179 10134 10140
intro 10141
mp 9211 10142 1984
mp 9317 1984 10143
intro 10144
gen 10145
mp 9213 1984 10146
intro 10147
dne 10148
mp 9280 1984 10149
intro 10150
gen 10151
mp 9216 9255 10152
intro 10153
dne 10154
intro 10155
mp 979 1984 1984
intro 10157
intro 10158
mp 1060 1984 10159
intro 10160
dne 10161
mp 979 10156 10162
intro 10163
mp 1058 1984 1984
intro 10165
intro 10166
mp 1060 1984 10167
intro 10168
dne 10169
mp 1058 10164 10170
intro 10171
mp 1061 1984 1984
intro 10173
intro 10174
mp 1063 1984 10175
intro 10176
dne 10177
mp 1061 10172 10178
intro 10179
mp 386 1984 1984
intro 10181
intro 10182
mp 1063 1984 10183
intro 10184
dne 10185
mp 386 10180 10186
intro 10187
mp 1064 10188 1984
mp 9191 1984 10189
intro 10190
gen 10191
mp 1066 1984 10192
intro 10193
dne 10194
mp 8909 1984 10195
intro 10196
gen 10197
mp 1069 1984 10198
intro 10199
dne 10200
intro 10201
intro 10202
gen 10203
gen 10204
gen 10205
mp 1109 9166 10206
intro 10207
imp 9333 89
imp 4197 10209
imp 10210 89
imp 10211 89
imp 386 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 9333 9209
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
spec 9229 17 9254
= 6625 3220
imp 10229 89
all 10230
imp 10231 89
+ 3225 500
= 17 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10232 10238
imp 10239 89
imp 10240 89
imp 4235 10241
imp 10242 89
imp 10243 89
imp 386 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
= 6638 9292
imp 10253 89
all 10254
imp 10255 89
+ 9297 391
= 17 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 10256 10262
imp 10263 89
imp 10264 89
imp 9288 10265
imp 10266 89
imp 10267 89
imp 386 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
= 127 10233
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 10232 10281
imp 10282 89
imp 10283 89
imp 9374 10284
imp 10285 89
imp 10286 89
imp 9344 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
spec 10274 5 1984
spec 10290 1 1984
mp 9333 10108 1984
intro 10295
mp 10211 9451 10296
intro 10297
mp 10214 10294 10298
intro 10299
mp 10292 10293 10300
intro 10301
intro 10302
mp 9320 1984 10122
mp 9334 10304 8804
intro 10305
mp 9337 10303 10306
intro 10307
mp 10221 1984 10129
intro 10309
dne 10310
mp 9208 10308 10311
intro 10312
mp 9333 1984 1984
intro 10314
intro 10315
mp 10221 1984 10316
intro 10317
dne 10318
mp 9333 10313 10319
intro 10320
mp 10222 10321 1984
mp 10276 1984 10322
intro 10323
gen 10324
mp 10224 1984 10325
intro 10326
dne 10327
mp 10252 1984 10328
intro 10329
gen 10330
mp 10227 10228 10331
intro 10332
dne 10333
intro 10334
mp 979 10335 10162
intro 10336
mp 1058 10337 10170
intro 10338
mp 1061 10339 10178
intro 10340
mp 386 10341 10186
intro 10342
mp 1064 10343 1984
mp 10220 1984 10344
intro 10345
gen 10346
mp 1066 1984 10347
intro 10348
dne 10349
mp 4180 1984 10350
intro 10351
gen 10352
mp 1069 1984 10353
intro 10354
dne 10355
intro 10356
intro 10357
gen 10358
gen 10359
gen 10360
mp 1078 10208 10361
intro 10362
* 276 391
s 10364
= 7 10365
imp 10366 89
all 10367
imp 10368 89
* 1 10365
+ 10370 5
= 506 10371
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 10369 10376
imp 10377 89
imp 10378 89
all 10379
imp 1030 89
all 10381
imp 10382 89
= 1916 315
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 313 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
all 10393
spec 498 500 1984
spec 10394 255 10395
spec 10383 5 10396
= 184 10365
imp 10398 89
all 10399
imp 10400 89
+ 10370 17
= 506 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10401 10407
imp 10408 89
* 253 506
s 10410
= 7 10411
imp 10412 89
all 10413
imp 10414 89
* 1 10411
+ 10416 5
= 555 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10415 10422
imp 10423 89
= 184 784
imp 10425 89
all 10426
imp 10427 89
* 1 784
+ 10429 17
= 500 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10428 10435
imp 10436 89
= 7 784
imp 10438 89
all 10439
imp 10440 89
+ 10429 5
= 500 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10441 10447
imp 10448 89
* 253 500
s 10450
= 184 10451
imp 10452 89
all 10453
imp 10454 89
* 1 10451
+ 10456 17
= 391 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 10455 10462
imp 10463 89
= 7 10451
imp 10465 89
all 10466
imp 10467 89
+ 10456 5
= 391 10469
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10468 10474
imp 10475 89
imp 10476 119
imp 10464 10477
s 2054
= 184 10479
imp 10480 89
all 10481
imp 10482 89
* 1 10479
+ 10484 17
= 506 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10483 10490
imp 10491 89
= 7 10479
imp 10493 89
all 10494
imp 10495 89
+ 10484 5
= 506 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10496 10502
imp 10503 89
imp 10504 119
imp 10492 10505
all 10506
* 276 506
s 10508
= 184 10509
imp 10510 89
all 10511
imp 10512 89
* 1 10509
+ 10514 17
= 555 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 10513 10520
imp 10521 89
= 7 10509
imp 10523 89
all 10524
imp 10525 89
+ 10514 5
= 555 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10526 10532
imp 10533 89
imp 10534 119
imp 10522 10535
all 10536
all 10537
= 1916 344
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 342 10543
imp 10544 89
= 1916 356
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 355 10550
imp 10551 89
imp 10552 119
imp 10545 10553
all 10554
all 10555
all 10556
spec 369 255 1984
spec 10557 142 10558
spec 10538 17 10559
spec 10507 1 10560
spec 10478 5 10561
= 444 142
imp 10563 89
all 10564
imp 10565 89
= 254 255
imp 10567 89
all 10568
imp 10569 89
imp 10424 10476
imp 10570 10571
imp 983 9655
all 10573
spec 10574 17 1984
spec 10572 1 10575
mp 10566 10576 1984
mp 10378 10577 1984
mp 10449 10562 10578
mp 10437 10579 1984
subst 10424 1 5 10580 1984
mp 10409 1984 10581
intro 10582
gen 10583
mp 10380 10397 10584
intro 10585
dne 10586
intro 10587
intro 10588
intro 10589
gen 10590
gen 10591
gen 10592
gen 10593
gen 10594
gen 10595
gen 10596
mp 1055 10363 10597
intro 10598
imp 772 731
imp 692 10600
all 10601
+ 255 17
+ 10603 1
= 10604 5
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 10602 10609
imp 10610 89
imp 10611 89
imp 692 10612
imp 10613 89
imp 10614 89
all 10615
+ 2460 1
= 10617 5
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 734 10622
imp 10623 89
imp 10624 89
imp 692 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
spec 744 128 1984
spec 10630 5 10631
imp 1030 322
imp 554 10633
all 10634
all 10635
imp 10636 89
imp 637 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 998 951
imp 983 10646
all 10647
all 10648
imp 10649 89
all 10650
= 8 255
imp 10652 89
all 10653
imp 10654 89
imp 10655 731
imp 692 10656
all 10657
imp 1030 951
imp 554 10659
all 10660
all 10661
imp 10662 89
all 10663
imp 10664 89
imp 6538 10665
imp 10658 10666
imp 692 10667
= 7951 5
imp 10669 89
all 10670
imp 10671 89
imp 9654 951
imp 888 10673
all 10674
all 10675
imp 10676 89
all 10677
imp 10678 89
imp 10672 10679
imp 734 10680
imp 692 10681
all 10682
= 8006 5
imp 10684 89
all 10685
imp 10686 89
= 1951 896
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 894 10692
imp 10693 89
imp 10694 951
imp 888 10695
all 10696
all 10697
imp 10698 89
all 10699
imp 10700 89
imp 10687 10701
imp 734 10702
imp 692 10703
all 10704
all 10705
spec 964 142 1984
spec 10706 127 10707
spec 10683 17 10708
spec 10668 1 10709
mp 692 10710 1984
mp 10602 10711 1984
= 3372 10603
imp 10713 89
all 10714
imp 10715 89
= 3384 2460
imp 10717 89
all 10718
imp 10719 89
imp 10621 6538
imp 10720 10721
= 7951 17
imp 10723 89
all 10724
imp 10725 89
imp 123 10672
imp 10726 10727
all 10728
spec 140 142 1984
spec 10729 3445 10730
spec 10722 1 10731
= 3445 3445
spec 10714 5 1984
refl 3445
law 10735
mp 10733 10734 10736
intro 10737
mp 10716 10732 10738
mp 10608 10739 1984
mp 8311 10712 10740
= 6573 2513
imp 10742 89
all 10743
imp 10744 89
+ 2518 255
= 17 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10745 10751
imp 10752 89
imp 9654 322
imp 2508 10754
all 10755
all 10756
imp 10757 89
imp 10753 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
* 256 127
s 10767
= 254 10768
imp 10769 89
all 10770
imp 10771 89
* 1 10768
+ 10773 142
= 5 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10772 10779
imp 10780 89
= 142 9197
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 9195 10786
imp 10787 89
= 127 9197
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 9195 10793
imp 10794 89
imp 10788 10795
imp 554 10796
all 10797
all 10798
imp 10799 89
imp 10781 10800
imp 10801 89
imp 10802 89
all 10803
imp 10655 399
imp 692 10805
all 10806
imp 6542 606
imp 692 10808
all 10809
* 501 142
s 10811
= 184 10812
imp 10813 89
all 10814
imp 10815 89
* 1 10812
+ 10817 17
= 5 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10816 10823
imp 10824 89
= 255 896
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 894 10830
imp 10831 89
imp 10832 910
imp 2508 10833
all 10834
all 10835
imp 10836 89
imp 10825 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 727 10842
imp 10810 10843
imp 874 10844
imp 727 602
imp 692 10846
all 10847
= 5 10430
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10428 10853
imp 10854 89
= 500 991
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 989 10860
imp 10861 89
= 127 991
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 989 10867
imp 10868 89
imp 10862 10869
imp 888 10870
all 10871
all 10872
imp 10873 89
imp 10855 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 772 10879
imp 10848 10880
imp 768 10881
all 10882
spec 926 1 1984
spec 925 5 10884
spec 10883 127 10885
spec 10845 17 10886
mp 688 10887 1984
mp 10807 10888 1984
= 10617 17
imp 10890 89
all 10891
imp 10892 89
= 128 2460
imp 10894 89
all 10895
imp 10896 89
= 143 2463
imp 10898 89
all 10899
imp 10900 89
+ 2463 1
= 10902 5
imp 10903 89
all 10904
imp 10905 89
imp 10906 936
imp 10901 10907
imp 123 8311
imp 8238 10909
all 10910
spec 140 17 1984
spec 10911 10603 10912
spec 10908 5 10913
+ 17 255
= 10915 10603
spec 10895 255 1984
spec 2239 255 2240
mp 10916 10917 10918
intro 10919
mp 10897 10914 10920
mp 10893 10921 1984
mp 132 10889 10922
= 6625 3184
imp 10924 89
all 10925
imp 10926 89
+ 3189 500
= 17 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10927 10933
imp 10934 89
imp 9677 322
imp 3165 10936
all 10937
all 10938
imp 10939 89
imp 10935 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
spec 10946 1 1984
imp 1030 10795
imp 554 10950
all 10951
all 10952
imp 10953 89
imp 10781 10954
imp 10955 89
spec 10761 17 1984
mp 10781 1984 1984
= 255 9547
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 9545 10963
imp 10964 89
= 142 9547
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 9545 10970
imp 10971 89
imp 10965 10972
imp 6325 10973
= 255 991
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 989 10979
imp 10980 89
imp 10862 10981
imp 3165 10982
all 10983
spec 10984 5 1984
spec 10974 1 10985
mp 554 10986 1984
* 276 555
s 10988
= 7 10989
imp 10990 89
all 10991
imp 10992 89
* 1 10989
+ 10994 5
= 1916 10995
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 10993 11000
imp 11001 89
imp 11002 10965
imp 6325 11003
imp 9677 10862
imp 3165 11005
all 11006
spec 11007 5 1984
spec 11004 1 11008
mp 554 11009 1984
mp 1030 11010 1984
mp 10788 10987 11011
intro 11012
intro 11013
gen 11014
gen 11015
mp 10953 10958 11016
intro 11017
mp 10956 10957 11018
intro 11019
mp 10763 10949 11020
intro 11021
intro 11022
mp 10799 1984 1984
intro 11024
intro 11025
mp 10801 1984 11026
intro 11027
dne 11028
mp 10799 11023 11029
intro 11030
intro 10958
intro 11032
mp 10801 1984 11033
intro 11034
dne 11035
mp 10781 11031 11036
intro 11037
mp 10802 11038 1984
mp 10948 1984 11039
intro 11040
gen 11041
mp 10804 10923 11042
intro 11043
dne 11044
mp 10766 1984 11045
intro 11046
gen 11047
mp 10651 10741 11048
intro 11049
dne 11050
intro 11051
mp 10608 1984 1984
intro 11053
intro 11054
mp 10610 1984 11055
intro 11056
dne 11057
mp 10608 11052 11058
intro 11059
mp 10602 1984 1984
intro 11061
intro 11062
mp 10610 1984 11063
intro 11064
dne 11065
mp 10602 11060 11066
intro 11067
mp 10611 1984 1984
intro 11069
intro 11070
mp 10613 1984 11071
intro 11072
dne 11073
mp 10611 11068 11074
intro 11075
mp 692 1984 1984
intro 11077
intro 11078
mp 10613 1984 11079
intro 11080
dne 11081
mp 692 11076 11082
intro 11083
mp 10614 11084 1984
mp 10645 1984 11085
intro 11086
gen 11087
mp 10616 10632 11088
intro 11089
dne 11090
gen 11091
gen 11092
gen 11093
gen 11094
mp 1015 10599 11095
intro 11096
imp 998 10795
imp 1492 11098
all 11099
all 11100
imp 11101 89
all 11102
imp 11103 89
imp 727 11104
all 11105
spec 11105 5 1984
mp 5475 11107 5501
intro 11108
= 184 253
imp 11110 89
all 11111
imp 11112 89
imp 11113 11098
all 11114
all 11115
imp 11116 89
all 11117
imp 11118 89
imp 819 11119
imp 11105 11120
all 11121
= 2 17
imp 11123 89
all 11124
imp 11125 89
imp 390 952
all 11127
all 11128
imp 11129 89
all 11130
imp 11131 89
imp 11126 11132
ind 11105
= 0 315
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 313 11139
imp 11140 89
imp 9204 11141
imp 390 11142
all 11143
all 11144
spec 11130 0 1984
= 184 17
imp 11147 89
all 11148
imp 11149 89
spec 196 5 1984
= 444 0
imp 11152 89
all 11153
imp 11154 89
imp 112 5610
imp 11155 11156
= 254 17
imp 11158 89
all 11159
imp 11160 89
imp 123 6487
imp 11161 11162
all 11163
spec 140 6 1984
spec 11164 0 11165
spec 11157 5 11166
mp 390 11167 1984
spec 112 5 1984
mp 11126 11168 11169
mp 11150 11151 11170
intro 11171
dne 11172
intro 11173
intro 11174
gen 11175
gen 11176
mp 11145 11146 11177
intro 11178
intro 11179
mp 11133 11134 11180
mp 727 1984 1984
= 184 256
imp 11183 89
all 11184
imp 11185 89
imp 1030 910
imp 11186 11187
all 11188
all 11189
imp 11190 89
all 11191
imp 11192 89
imp 9554 89
all 11194
imp 998 89
all 11196
imp 11197 89
= 555 315
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 313 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
all 11208
spec 498 255 1984
spec 11209 142 11210
spec 11198 5 11211
imp 9654 10869
imp 505 11213
all 11214
all 11215
imp 11216 89
all 11217
imp 11218 89
= 184 2198
imp 11220 89
all 11221
imp 11222 89
* 1 2198
+ 11224 17
= 5 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11223 11230
imp 11231 89
imp 10981 10869
imp 983 11233
all 11234
all 11235
imp 11236 89
imp 11232 11237
imp 11238 89
imp 11239 89
all 11240
imp 10655 659
imp 692 11242
all 11243
* 256 500
s 11245
= 184 11246
imp 11247 89
all 11248
imp 11249 89
* 1 11246
+ 11251 17
= 5 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 11250 11257
imp 11258 89
= 500 1023
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 1021 11264
imp 11265 89
= 127 1023
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 1021 11271
imp 11272 89
imp 11266 11273
imp 554 11274
all 11275
all 11276
imp 11277 89
imp 11259 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 10655 11283
imp 11244 11284
imp 5670 11285
imp 727 395
imp 692 11287
all 11288
= 5 10402
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
imp 10401 11294
imp 11295 89
= 391 9647
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
imp 9645 11301
imp 11302 89
= 127 9647
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 9645 11308
imp 11309 89
imp 11303 11310
imp 888 11311
all 11312
all 11313
imp 11314 89
imp 11296 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 6542 11320
imp 11289 11321
imp 5699 11322
all 11323
= 506 896
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 894 11329
imp 11330 89
imp 11331 910
imp 888 11332
all 11333
all 11334
imp 11335 89
imp 884 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 727 11341
imp 877 11342
imp 874 11343
all 11344
all 11345
spec 926 5 1984
spec 11346 127 11347
spec 11324 17 11348
spec 11286 1 11349
mp 768 11350 1984
= 8 391
imp 11352 89
all 11353
imp 11354 89
imp 11355 659
imp 692 11356
spec 11357 1 1984
mp 692 11358 1984
= 143 500
imp 11360 89
all 11361
imp 11362 89
imp 8311 123
imp 5581 11364
spec 140 1 1984
spec 139 127 11366
spec 11365 255 11367
mp 772 11368 1984
mp 11363 11369 1984
mp 6542 11359 11370
intro 11371
intro 11372
gen 11373
mp 775 11351 11374
= 7951 142
imp 11376 89
all 11377
imp 11378 89
imp 10687 123
imp 9817 11380
spec 139 500 11366
spec 11381 127 11382
* 253 391
s 11384
= 7 11385
imp 11386 89
all 11387
imp 11388 89
* 1 11385
+ 11390 5
= 506 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 11389 11396
imp 11397 89
= 8 506
imp 11399 89
all 11400
imp 11401 89
imp 11398 11402
= 8 555
imp 11404 89
all 11405
imp 11406 89
imp 1030 11407
all 11408
= 8 1916
imp 11410 89
all 11411
imp 11412 89
imp 10390 11413
all 11414
all 11415
spec 931 500 1984
spec 11416 255 11417
spec 11409 17 11418
spec 11403 1 11419
mp 9554 11420 1984
mp 11355 11383 11421
mp 11379 11422 1984
mp 772 11375 11423
imp 9677 11273
imp 1119 11425
all 11426
all 11427
imp 11428 89
all 11429
imp 11430 89
spec 11429 1 1984
= 5 255
imp 11433 89
= 444 391
imp 11435 89
all 11436
imp 11437 89
= 500 10527
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 10526 11443
imp 11444 89
= 142 10527
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 10526 11450
imp 11451 89
imp 11445 11452
imp 11438 11453
= 255 9647
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 9645 11459
imp 11460 89
imp 11303 11461
imp 2508 11462
all 11463
spec 11464 5 1984
spec 11454 1 11465
mp 983 11466 1984
* 276 1916
s 11468
= 7 11469
imp 11470 89
all 11471
imp 11472 89
* 1 11469
+ 11474 5
= 1951 11475
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 11473 11480
imp 11481 89
imp 11482 11445
imp 11438 11483
imp 9701 11303
imp 2508 11485
all 11486
spec 11487 5 1984
spec 11484 1 11488
mp 983 11489 1984
mp 9654 11490 1984
mp 10981 11467 11491
intro 11492
spec 9819 255 9820
spec 9826 255 9827
mp 505 11495 1984
mp 5586 11494 11496
mp 11434 11497 1984
mp 983 11493 11498
mp 10869 1984 11499
intro 11500
* 6 506
s 11502
= 184 11503
imp 11504 89
all 11505
imp 11506 89
* 1 11503
+ 11508 17
= 142 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11507 11514
imp 11515 89
subst 1237 5 255 1984 3326
* 501 555
s 11518
= 7 11519
imp 11520 89
all 11521
imp 11522 89
* 1 11519
+ 11524 5
= 1916 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11523 11530
imp 11531 89
* 1115 506
s 11533
= 7 11534
imp 11535 89
all 11536
imp 11537 89
* 1 11534
+ 11539 5
= 142 11540
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11538 11545
imp 11546 89
= 254 11519
imp 11548 89
all 11549
imp 11550 89
+ 11524 142
= 1916 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11551 11557
imp 11558 89
* 1115 1916
s 11560
= 6573 11561
imp 11562 89
all 11563
imp 11564 89
* 1 11561
+ 11566 255
= 1951 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11565 11572
imp 11573 89
= 7 11561
imp 11575 89
all 11576
imp 11577 89
+ 11566 5
= 1951 11579
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
imp 11578 11584
imp 11585 89
imp 11586 8332
imp 11574 11587
* 3018 1951
s 11589
= 184 11590
imp 11591 89
all 11592
imp 11593 89
* 1 11590
+ 11595 17
= 3166 11596
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 11594 11601
imp 11602 89
= 7 11590
imp 11604 89
all 11605
imp 11606 89
+ 11595 5
= 3166 11608
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11607 11613
imp 11614 89
imp 11615 119
imp 11603 11616
all 11617
* 276 3166
s 11619
= 184 11620
imp 11621 89
all 11622
imp 11623 89
* 1 11620
+ 11625 17
= 3258 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11624 11631
imp 11632 89
= 7 11620
imp 11634 89
all 11635
imp 11636 89
+ 11625 5
= 3258 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 11637 11643
imp 11644 89
imp 11645 119
imp 11633 11646
all 11647
all 11648
= 9752 344
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 342 11654
imp 11655 89
= 9752 356
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 355 11661
imp 11662 89
imp 11663 119
imp 11656 11664
all 11665
all 11666
all 11667
spec 369 555 1984
spec 11668 506 11669
spec 11649 255 11670
spec 11618 127 11671
spec 11588 1 11672
mp 11559 11673 1984
mp 11532 11674 1984
subst 11547 127 1 11675 1984
intro 11676
* 6 1916
s 11678
= 184 11679
imp 11680 89
all 11681
imp 11682 89
* 1 11679
+ 11684 17
= 1951 11685
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 11683 11690
imp 11691 89
refl 255
law 11693
subst 6113 255 5 11517 11694
subst 11692 5 255 11695 1984
mp 11532 11677 11696
subst 11516 255 5 11517 11697
mp 10869 1984 11698
intro 11699
mp 11434 11501 11700
intro 11701
dne 11702
intro 11703
intro 11704
gen 11705
gen 11706
mp 11216 11432 11707
intro 11708
intro 11709
mp 11236 1984 1984
intro 11711
intro 11712
mp 11238 1984 11713
intro 11714
dne 11715
mp 11236 11710 11716
intro 11717
mp 11232 1984 1984
intro 11719
intro 11720
mp 11238 1984 11721
intro 11722
dne 11723
mp 11232 11718 11724
intro 11725
mp 11239 11726 1984
mp 11431 1984 11727
intro 11728
gen 11729
mp 11241 11424 11730
intro 11731
dne 11732
mp 11219 1984 11733
intro 11734
gen 11735
mp 11195 11212 11736
intro 11737
dne 11738
mp 11193 1984 11739
intro 11740
gen 11741
mp 11103 11182 11742
intro 11743
dne 11744
intro 11745
= 25 183
imp 11747 89
all 11748
imp 11749 89
imp 201 123
imp 11750 11751
spec 139 208 11366
spec 11752 17 11753
spec 117 1 1984
mp 117 11754 11755
mp 819 11756 1984
mp 727 11746 11757
intro 11758
intro 11759
gen 11760
mp 11122 11181 11761
mp 11106 11109 11762
intro 11763
intro 11764
intro 11765
gen 11766
gen 11767
gen 11768
gen 11769
mp 965 11097 11770
intro 11771
mp 319 1984 1984
intro 11773
intro 11774
mp 321 1984 11775
intro 11776
dne 11777
+ 5 314
= 11779 142
spec 5579 314 1984
* 5 338
+ 17 11782
= 11783 1
subst 6086 142 315 1984 6672
spec 2344 314 2345
subst 11784 315 142 11785 11786
mp 11780 11781 11787
intro 11788
mp 5581 1984 11789
intro 11790
gen 11791
mp 318 11778 11792
intro 11793
dne 11794
intro 11795
gen 11796
gen 11797
gen 11798
gen 11799
mp 932 11772 11800
intro 11801
s 6617
* 11803 1
* 2198 17
s 11805
= 11804 11806
imp 11807 89
all 11808
imp 11809 89
imp 1401 11810
all 11811
imp 11812 89
all 11813
imp 219 602
imp 692 11815
all 11816
* 6 500
s 11818
* 11819 1
* 9541 17
s 11821
= 11820 11822
imp 11823 89
all 11824
imp 11825 89
imp 819 11826
all 11827
imp 11828 89
all 11829
imp 11830 89
imp 11817 11831
imp 768 11832
spec 836 17 1984
spec 11833 5 11834
mp 874 11835 1984
mp 877 11836 1984
= 444 2198
imp 11838 89
all 11839
imp 11840 89
+ 11224 127
= 5 11842
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
imp 11841 11847
imp 11848 89
imp 998 10869
imp 983 11850
all 11851
all 11852
imp 11853 89
imp 11849 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
* 338 5
s 11860
* 337 255
+ 11862 17
* 11861 11863
+ 255 11864
= 11865 344
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 342 11870
imp 11871 89
* 11246 127
s 11873
* 11245 391
+ 11875 142
* 11874 11876
+ 391 11877
= 11878 896
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 894 11883
imp 11884 89
imp 903 11885
imp 888 11886
all 11887
all 11888
imp 11889 89
imp 11872 11890
imp 11891 89
s 323
* 308 142
+ 11894 5
* 11893 11895
+ 142 11896
spec 11857 11897 1984
= 25 337
imp 11899 89
all 11900
imp 11901 89
imp 136 9825
spec 190 5 1984
spec 11903 308 11904
= 143 337
imp 11906 89
all 11907
imp 11908 89
imp 8311 136
imp 6530 11910
= 143 17
imp 11912 89
all 11913
imp 11914 89
imp 123 936
imp 11915 11916
all 11917
spec 140 5 1984
spec 11918 127 11919
spec 11911 308 11920
mp 5495 11921 1984
+ 9415 1
= 11923 337
imp 11924 89
all 11925
imp 11926 89
= 143 9415
imp 11928 89
all 11929
imp 11930 89
* 51 255
= 3372 11932
imp 11933 89
all 11934
imp 11935 89
+ 11932 1
= 11937 5
imp 11938 89
all 11939
imp 11940 89
imp 11941 8311
imp 11936 11942
= 3384 17
imp 11944 89
all 11945
imp 11946 89
imp 123 6538
imp 11947 11948
all 11949
spec 140 127 1984
spec 11950 2244 11951
spec 11943 308 11952
= 127 2244
spec 8333 2244 8334
= 1 9415
spec 56 127 1984
refl 2244
law 11958
subst 11956 2244 127 11957 11959
mp 11954 11955 11960
mp 11931 11953 11961
= 143 142
imp 11963 89
all 11964
imp 11965 89
= 11937 261
imp 11967 89
all 11968
imp 11969 89
imp 8311 11970
imp 6483 11971
= 371 256
imp 11973 89
all 11974
imp 11975 89
+ 2242 1
= 11977 572
imp 11978 89
all 11979
imp 11980 89
imp 123 11981
imp 11976 11982
all 11983
= 11977 163
imp 11985 89
all 11986
imp 11987 89
imp 123 11988
imp 874 11989
all 11990
all 11991
spec 172 51 1984
spec 11992 183 11993
spec 11984 127 11994
spec 11972 127 11995
spec 475 17 1984
mp 6479 11996 11997
spec 107 127 1984
mp 11966 11998 11999
mp 11927 11962 12000
mp 11909 11922 12001
mp 11902 11905 12002
mp 342 1984 12003
* 1 11895
+ 12005 142
* 12006 309
+ 12007 5
= 11897 12008
spec 11867 12006 1984
s 851
* 12011 11863
+ 255 12012
* 1 11863
+ 12014 255
* 12015 338
+ 12016 17
= 12013 12017
* 2198 1
s 12019
* 2197 500
+ 12021 5
* 12020 12022
+ 500 12023
* 1 12022
+ 12025 500
* 12026 2198
+ 12027 5
= 12024 12028
all 12029
* 11246 1
s 12031
* 11245 17
+ 12033 5
* 12032 12034
+ 17 12035
* 1 12034
+ 12037 17
* 12038 11246
+ 12039 5
= 12036 12040
all 12041
all 12042
spec 849 308 1984
spec 12043 142 12044
spec 12030 5 12045
spec 12018 1 12046
mp 12009 12010 12047
intro 12048
mp 11869 12004 12049
intro 12050
mp 11872 1984 12051
* 890 1
= 12053 11877
imp 12054 89
all 12055
imp 12056 89
* 10365 1
= 12058 5
imp 12059 89
all 12060
imp 12061 89
+ 506 5
= 12063 10402
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
imp 10401 12068
imp 12069 89
imp 12062 12070
imp 10409 12071
+ 12021 127
* 11806 12073
= 184 10411
imp 12075 89
all 12076
imp 12077 89
+ 10416 17
= 555 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12078 12084
imp 12085 89
* 10411 1
= 12087 5
imp 12088 89
all 12089
imp 12090 89
+ 555 5
= 12092 12079
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
imp 12078 12097
imp 12098 89
imp 12091 12099
imp 12086 12100
all 12101
= 184 10989
imp 12103 89
all 12104
imp 12105 89
+ 10994 17
= 1916 12107
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
imp 12106 12112
imp 12113 89
* 10989 1
= 12115 5
imp 12116 89
all 12117
imp 12118 89
+ 1916 5
= 12120 12107
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12106 12125
imp 12126 89
imp 12119 12127
imp 12114 12128
all 12129
all 12130
= 1951 344
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 342 12136
imp 12137 89
+ 1951 5
= 12139 344
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 342 12144
imp 12145 89
imp 855 12146
imp 12138 12147
all 12148
all 12149
all 12150
spec 869 500 1984
spec 12151 255 12152
spec 12131 5 12153
spec 12102 1 12154
spec 12072 12074 12155
mp 903 12156 1984
= 12053 11874
imp 12158 89
all 12159
imp 12160 89
* 501 391
s 12162
* 12163 142
s 12164
= 12058 12165
imp 12166 89
all 12167
imp 12168 89
* 12165 5
= 12058 12170
imp 12171 89
all 12172
imp 12173 89
imp 12169 12174
= 12087 17
imp 12176 89
all 12177
imp 12178 89
= 12087 69
imp 12180 89
all 12181
imp 12182 89
imp 12179 12183
all 12184
spec 712 11803 1984
spec 12185 11806 12186
spec 12175 12073 12187
* 6 391
s 12189
* 12190 1
= 12191 12165
imp 12192 89
all 12193
imp 12194 89
imp 6073 12195
spec 12196 5 1984
mp 888 12197 1984
mp 12161 12188 12198
mp 12057 12157 12199
intro 12200
intro 12201
gen 12202
gen 12203
mp 11889 12052 12204
intro 12205
mp 11892 11898 12206
intro 12207
mp 11859 1984 12208
intro 12209
gen 12210
mp 11814 11837 12211
intro 12212
dne 12213
intro 12214
intro 12215
intro 12216
gen 12217
gen 12218
gen 12219
gen 12220
mp 927 11802 12221
intro 12222
mp 342 1984 1984
intro 12224
intro 12225
mp 350 1984 12226
intro 12227
dne 12228
mp 342 1984 12229
mp 348 1984 1984
intro 12231
intro 12232
mp 350 1984 12233
intro 12234
dne 12235
+ 500 17
= 12237 11842
imp 12238 89
all 12239
imp 12240 89
= 12019 17
imp 12242 89
all 12243
+ 11251 142
= 3027 12245
imp 12246 89
all 12247
imp 12248 89
* 8 2198
+ 12250 127
= 12237 12251
spec 12247 8 1984
* 18 11246
+ 12254 142
= 2238 12255
* 5 2198
+ 12257 127
= 1 391
refl 500
law 12260
subst 12259 500 12258 1984 12261
* 17 11246
+ 12263 142
+ 12264 1
= 12265 12255
* 11246 5
= 1 12267
refl 12019
law 12269
subst 12268 12019 17 1984 12270
subst 1217 17 12019 12271 6873
+ 12264 12267
= 12273 1
* 1 5042
* 5 5042
* 5 255
+ 12277 127
+ 12276 12278
+ 5 12279
+ 4418 12280
+ 12275 12281
+ 1 12282
= 1 12255
= 12255 1
+ 12276 12277
+ 5 12286
+ 4418 12287
+ 12275 12288
+ 1 12289
+ 12290 127
* 5 5107
* 17 5107
+ 12293 7338
+ 17 12294
+ 7474 12295
+ 12292 12296
+ 5 12297
+ 12298 142
= 12299 1
+ 12289 127
+ 1 12301
+ 12297 142
+ 5 12303
= 12304 8
= 12303 1
+ 12288 127
+ 12275 12307
+ 12296 142
+ 12292 12309
+ 12292 1
= 12310 12311
= 12309 1
+ 12287 127
+ 4418 12314
+ 12295 142
+ 7474 12316
+ 7474 1
= 12317 12318
= 12316 1
+ 12286 127
+ 5 12321
+ 12294 142
+ 17 12323
= 12324 25
+ 12294 1
+ 7338 1
+ 12293 12327
= 12326 12328
* 500 391
* 127 12330
+ 12331 5
+ 12332 1
+ 12331 8
= 12333 12334
all 12335
spec 23 12276 1984
spec 12336 12277 12337
spec 12329 127 12338
refl 12322
law 12340
subst 12325 12321 12279 12339 12341
+ 12295 1
+ 17 12326
= 12343 12344
+ 127 8
= 174 12346
all 12347
spec 23 5 1984
spec 12348 12286 12349
spec 12345 127 12350
subst 12320 12322 12280 12342 12351
refl 12315
law 12353
subst 12319 12314 12280 12352 12354
+ 12296 1
+ 7474 12343
= 12356 12357
+ 7476 5
+ 12359 1
+ 7476 8
= 12360 12361
all 12362
spec 23 4418 1984
spec 12363 12287 12364
spec 12358 127 12365
subst 12313 12315 12281 12355 12366
refl 12308
law 12368
subst 12312 12307 12281 12367 12369
+ 12297 1
+ 12292 12356
= 12371 12372
* 17 12330
+ 12374 5
+ 12375 1
+ 12374 8
= 12376 12377
all 12378
spec 23 12275 1984
spec 12379 12288 12380
spec 12373 127 12381
subst 12306 12308 12282 12370 12382
refl 12302
law 12384
subst 12305 12301 12282 12383 12385
+ 12298 1
+ 5 12371
= 12387 12388
spec 22 12289 3733
spec 12389 127 12390
subst 12300 12302 12283 12386 12391
= 12255 3689
= 12254 1
+ 5042 255
+ 51 12395
* 13 12396
+ 5107 500
+ 51 12398
* 8164 12399
= 12400 1
+ 12275 4418
+ 1 12402
+ 12403 12287
+ 12292 7474
+ 5 12405
+ 12406 12295
= 12407 1
+ 12402 12287
+ 1 12409
+ 12405 12295
+ 5 12411
= 12412 8
+ 12405 1
+ 12292 12318
= 12414 12415
spec 12379 4418 12380
spec 12416 12287 12417
refl 12410
law 12419
subst 12413 12409 12289 12418 12420
+ 12406 1
+ 5 12414
= 12422 12423
spec 22 12402 3733
spec 12424 12287 12425
subst 12408 12410 12290 12421 12426
* 1 12396
* 5 12396
+ 12428 12429
* 5 12399
* 17 12399
+ 12431 12432
= 12433 1
+ 12403 12429
+ 12406 12432
= 12436 12422
= 12432 1
* 5 51
* 5 12395
+ 12439 12440
* 17 12398
+ 4819 12442
= 12443 1
+ 5 12440
+ 17 12442
= 12446 25
+ 5107 1
* 17 12448
+ 12293 70
= 12449 12450
* 127 8
+ 163 701
= 12452 12453
all 12454
spec 74 5 1984
spec 12455 5042 12456
spec 12451 255 12457
refl 12445
law 12459
subst 12447 12440 12286 12458 12460
+ 1 12442
= 12443 12462
spec 53 5 1984
refl 12441
law 12465
subst 12463 12439 5 12464 12466
subst 12444 12445 12287 12461 12467
* 17 371
+ 4819 70
= 12469 12470
spec 12455 51 12456
spec 12471 12395 12472
subst 12438 12441 12287 12468 12473
refl 12435
law 12475
subst 12437 12429 12287 12474 12476
+ 1 12432
= 12433 12478
= 12431 1
* 1 12395
+ 52 12481
* 5 12398
+ 12439 12483
= 12484 1
+ 1 12481
+ 5 12483
= 12487 8
* 5 12448
+ 12292 59
= 12489 12490
spec 74 1 1984
spec 73 5042 12492
spec 12491 255 12493
refl 12486
law 12495
subst 12488 12481 12402 12494 12496
+ 1 12483
= 12484 12498
spec 53 1 1984
refl 12482
law 12501
subst 12499 52 1 12500 12502
subst 12485 12486 12403 12497 12503
* 5 371
+ 12439 59
= 12505 12506
spec 73 51 12492
spec 12507 12395 12508
subst 12480 12482 12403 12504 12509
refl 12430
law 12511
subst 12479 12428 12403 12510 12512
subst 12434 12435 12404 12477 12513
* 8164 1
+ 59 70
= 12515 12516
spec 80 1 1984
spec 79 5 12518
spec 12517 12396 12519
subst 12401 12430 12404 12514 12520
subst 12401 12404 12290 12427 12521
* 13 2198
* 8164 11246
= 12524 12515
= 11246 1
+ 12395 51
+ 12398 51
= 12528 1
+ 51 255
+ 5042 12530
+ 5107 371
+ 51 12448
= 12532 12533
+ 12330 8
+ 12330 1
+ 5 12536
= 12535 12537
all 12538
spec 34 5042 1984
spec 12539 51 12540
spec 12534 255 12541
+ 5042 3435
+ 500 51
+ 5107 12544
= 12545 12448
spec 7822 51 7823
refl 12543
law 12548
subst 12546 3435 12530 12547 12549
+ 12398 1
+ 5107 3384
= 12551 12552
+ 12330 5
+ 12554 1
= 12555 12535
all 12556
spec 23 5042 1984
spec 12557 255 12558
spec 12553 51 12559
subst 12529 12543 12531 12550 12560
subst 12529 12531 12396 12542 12561
s 12395
= 1 12528
+ 12395 0
s 12565
+ 12398 0
s 12567
= 12568 208
add0 12395
law 12570
refl 12566
law 12572
subst 12569 12565 12395 12571 12573
addS 12395 0
law 12575
subst 12529 12566 12563 12574 12576
refl 12527
law 12578
subst 12564 12527 12563 12577 12579
= 11246 208
= 11245 1
* 3421 255
* 12530 500
= 12584 1
+ 255 5042
spec 7822 5042 7823
+ 11932 5042
* 51 500
+ 12589 5107
+ 1 5107
= 12590 12591
spec 56 255 1984
refl 12588
law 12594
subst 12592 11932 255 12593 12595
* 12530 1
+ 55 1306
= 12597 12598
spec 2255 142 2256
spec 12599 255 12600
subst 12585 12588 12586 12596 12601
subst 12585 12586 12395 12587 12602
= 11245 7362
= 256 1
= 1 3435
= 3435 1
+ 142 0
s 12608
= 2690 208
add0 142
law 12611
refl 12609
law 12613
subst 12610 12608 142 12612 12614
addS 142 0
law 12616
subst 12607 12609 253 12615 12617
refl 3433
law 12619
subst 12606 3433 253 12618 12620
subst 12605 3433 3421 3438 12621
refl 2197
law 12623
subst 12604 253 3421 12622 12624
subst 12582 12583 12395 12603 12625
refl 2198
law 12627
subst 12581 2197 12395 12626 12628
subst 12526 12563 12527 12580 12629
subst 12526 12527 12396 12562 12630
refl 12523
law 12632
subst 12525 2198 12396 12631 12633
= 12254 11251
refl 12250
law 12636
subst 12635 8 13 8186 12637
subst 12394 12523 12397 12634 12638
subst 12394 12397 12290 12522 12639
refl 12251
law 12641
subst 12393 12250 12290 12640 12642
subst 12285 12291 12283 12392 12643
subst 12284 12251 12283 12644 12642
+ 12280 12403
+ 7338 142
+ 12293 12647
+ 17 12648
+ 12649 12406
= 12650 1
+ 4418 12279
+ 12275 12652
+ 1 12653
+ 5 12654
+ 7474 12648
+ 12292 12656
+ 5 12657
+ 17 12658
= 12659 1
+ 5 12653
+ 1 12661
+ 17 12657
+ 5 12663
= 12664 8
= 12663 1
+ 5 12652
+ 12275 12667
+ 17 12656
+ 12292 12669
= 12670 12311
+ 17 12318
+ 7474 25
= 12672 12673
+ 5 128
= 12346 12675
all 12676
spec 34 5 1984
spec 12677 4418 12678
spec 12674 12279 12679
refl 12668
law 12681
subst 12671 12667 12281 12680 12682
+ 17 12311
+ 12292 25
= 12684 12685
spec 12677 12275 12678
spec 12686 12652 12687
subst 12666 12668 12282 12683 12688
refl 12662
law 12690
subst 12665 12661 12282 12689 12691
spec 12677 1 12678
spec 32 12653 12693
subst 12660 12662 12283 12692 12694
+ 12279 12403
+ 5 12696
+ 12648 12406
+ 17 12698
= 12699 25
= 12698 1
+ 4418 12278
+ 12275 12702
+ 1 12703
+ 12276 12704
+ 7474 12647
+ 12292 12706
+ 5 12707
+ 12293 12708
= 12709 1
+ 12276 12703
+ 1 12711
+ 12293 12707
+ 5 12713
= 12714 8
= 12713 1
+ 12276 12702
+ 12275 12717
+ 12293 12706
+ 12292 12719
= 12720 12311
+ 12293 12318
+ 12293 1
+ 7474 12723
= 12722 12724
+ 12331 1
+ 5 12726
= 12334 12727
all 12728
spec 34 12276 1984
spec 12729 4418 12730
spec 12725 12278 12731
refl 12718
law 12733
subst 12721 12717 12652 12732 12734
+ 12293 12311
+ 12292 12723
= 12736 12737
spec 12729 12275 12730
spec 12738 12702 12739
subst 12716 12718 12653 12735 12740
refl 12712
law 12742
subst 12715 12711 12653 12741 12743
+ 12293 8
+ 5 12723
= 12745 12746
spec 12729 1 12730
spec 12747 12703 12748
subst 12710 12712 12654 12744 12749
+ 12278 12403
+ 12276 12751
+ 12647 12406
+ 12293 12753
= 12754 12723
= 12753 1
+ 4418 127
+ 12275 12757
+ 1 12758
+ 12277 12759
+ 7474 142
+ 12292 12761
+ 5 12762
+ 7338 12763
= 12764 1
+ 12277 12758
+ 1 12766
+ 7338 12762
+ 5 12768
= 12769 8
= 12768 1
+ 12277 12757
+ 12275 12772
+ 7338 12761
+ 12292 12774
= 12775 12311
+ 7338 12318
+ 7474 12327
= 12777 12778
+ 7405 8
+ 7405 1
+ 5 12781
= 12780 12782
all 12783
spec 34 12277 1984
spec 12784 4418 12785
spec 12779 127 12786
refl 12773
law 12788
subst 12776 12772 12702 12787 12789
+ 7338 12311
+ 12292 12327
= 12791 12792
spec 12784 12275 12785
spec 12793 12757 12794
subst 12771 12773 12703 12790 12795
refl 12767
law 12797
subst 12770 12766 12703 12796 12798
+ 7338 8
+ 5 12327
= 12800 12801
spec 12784 1 12785
spec 12802 12758 12803
subst 12765 12767 12704 12799 12804
+ 127 12403
+ 12277 12806
+ 142 12406
+ 7338 12808
= 12809 12327
= 12808 1
+ 127 12402
+ 1 12812
+ 142 12405
+ 5 12814
= 12815 8
= 12814 1
+ 127 4418
+ 12275 12818
+ 142 7474
+ 12292 12820
= 12821 12311
spec 3690 4418 3691
refl 12819
law 12824
subst 12822 12818 12757 12823 12825
+ 142 12311
+ 12292 143
= 12827 12828
spec 3702 12275 3703
spec 12829 4418 12830
subst 12817 12819 12758 12826 12831
refl 12813
law 12833
subst 12816 12812 12758 12832 12834
spec 3702 1 3703
spec 3428 12402 12836
subst 12811 12813 12759 12835 12837
refl 12807
law 12839
subst 12810 12806 12759 12838 12840
+ 12647 1
+ 7338 143
= 12842 12843
+ 7405 5
+ 12845 1
= 12846 12780
all 12847
spec 23 12277 1984
spec 12848 127 12849
spec 12844 12403 12850
subst 12756 12807 12760 12841 12851
subst 12756 12760 12704 12805 12852
refl 12752
law 12854
subst 12755 12751 12704 12853 12855
+ 12648 1
+ 12293 12842
= 12857 12858
spec 12336 12278 12337
spec 12859 12403 12860
subst 12701 12752 12705 12856 12861
subst 12701 12705 12654 12750 12862
refl 12697
law 12864
subst 12700 12696 12654 12863 12865
+ 12649 1
+ 17 12857
= 12867 12868
spec 12348 12279 12349
spec 12869 12403 12870
subst 12651 12697 12655 12866 12871
subst 12651 12655 12283 12695 12872
+ 12280 12019
+ 12649 12267
= 12875 12867
= 12267 1
* 12396 1
* 12399 5
= 12879 1
* 12395 1
+ 55 12881
* 12398 5
+ 372 12883
= 12884 1
+ 1 12881
+ 5 12883
= 12887 8
= 12883 1
+ 5325 1306
* 5107 5
+ 12891 3962
= 12892 1
+ 12275 1306
+ 12292 3962
= 12895 12311
= 3963 7362
spec 66 255 1984
spec 12897 1 12898
refl 12894
law 12900
subst 12896 1306 4418 12899 12901
= 12892 8483
= 12891 1
* 142 4418
* 255 7474
= 12906 1
* 5298 255
* 12277 1
* 5 1306
= 12909 12910
spec 85 142 5394
spec 12911 255 12912
* 1339 255
* 1304 500
= 12915 7362
spec 4419 1 4420
refl 12914
law 12918
subst 12916 1339 5298 12917 12919
= 1 12915
spec 8858 1 8859
spec 5310 255 12922
subst 12921 12914 12905 12923 12919
subst 12907 12914 12908 12920 12924
subst 12907 12908 12275 12913 12925
* 255 3962
= 12927 1306
refl 5326
law 12929
subst 12928 1306 4418 12899 12930
* 5107 1
* 255 3963
= 12932 12933
spec 8858 255 8859
spec 12934 1 12935
subst 12904 5326 12905 12931 12936
subst 12904 12905 12275 12926 12937
refl 12890
law 12939
subst 12903 5325 12275 12938 12940
subst 12893 12894 12402 12902 12941
* 12398 1
+ 12932 3963
= 12943 12944
* 12554 1
* 12330 1
+ 12947 59
= 12946 12948
all 12949
spec 80 5042 1984
spec 12950 255 12951
spec 12945 1 12952
subst 12889 12890 12402 12942 12953
refl 12886
law 12955
subst 12888 12881 12402 12954 12956
+ 1 12883
= 12884 12958
spec 56 1 1984
refl 12882
law 12961
subst 12959 55 1 12960 12962
subst 12885 12886 12403 12957 12963
* 12399 1
+ 55 12943
= 12965 12966
spec 2255 12395 2256
spec 12967 1 12968
subst 12880 12882 12403 12964 12969
= 12267 64
subst 12971 2198 12396 12631 12270
subst 12877 12878 12403 12970 12972
refl 12874
law 12974
subst 12876 12019 12403 12973 12975
+ 1 12267
= 12273 12977
= 12264 1
= 12264 3689
= 12263 1
= 12263 70
refl 12257
law 12983
subst 12982 2198 12396 12631 12984
subst 12981 12429 12287 12474 12985
refl 12258
law 12987
subst 12980 12257 12287 12986 12988
subst 12979 12314 12280 12352 12989
+ 12258 12019
refl 12991
law 12992
subst 12978 12258 12280 12990 12993
subst 12274 12874 12646 12976 12994
subst 12274 12646 12283 12873 12995
subst 12274 12283 12251 12645 12996
subst 12266 12019 17 12272 12997
subst 12256 12258 500 12262 12998
mp 12252 12253 12999
intro 13000
mp 12249 1984 13001
intro 13002
gen 13003
mp 12244 1984 13004
intro 13005
dne 13006
mp 12241 1984 13007
intro 13008
gen 13009
mp 347 12236 13010
intro 13011
dne 13012
mp 860 12230 13013
intro 13014
intro 13015
intro 13016
gen 13017
gen 13018
gen 13019
gen 13020
gen 13021
mp 870 12223 13022
intro 13023
* 966 1434
+ 127 13025
= 13026 1
* 1 2227
* 127 127
* 17 13029
* 1 13030
+ 17 1570
+ 5 13032
+ 13031 13033
+ 5377 13034
+ 13028 13035
+ 64 13036
* 5 1434
+ 13038 127
* 13039 253
+ 13040 17
= 1 13041
= 13041 1
+ 13031 13032
+ 5377 13044
+ 13028 13045
+ 64 13046
+ 13047 5
* 5 1565
* 142 142
* 127 13050
* 5 13051
+ 127 1788
+ 13052 13053
+ 5277 13054
+ 13049 13055
+ 2334 13056
+ 13057 17
= 13058 1
+ 13046 5
+ 64 13060
+ 13056 17
+ 2334 13062
+ 2334 1
= 13063 13064
= 13062 1
+ 13045 5
+ 13028 13067
+ 13055 17
+ 13049 13069
+ 13049 1
= 13070 13071
= 13069 1
+ 13044 5
+ 5377 13074
+ 13054 17
+ 5277 13076
+ 5277 1
= 13077 13078
= 13076 1
+ 13032 5
+ 13031 13081
+ 13053 17
+ 13052 13083
+ 13052 1
= 13084 13085
= 13083 1
+ 5 1570
+ 17 13088
+ 127 25
+ 17 128
= 13090 13091
spec 3429 5 3430
spec 13092 1570 13093
+ 1570 5
+ 17 13095
+ 1788 17
+ 127 13097
= 13098 128
+ 1788 1
+ 1 1788
= 13100 13101
spec 15 1570 1984
spec 13102 5 13103
refl 13096
law 13105
subst 13099 13095 13088 13104 13106
+ 13053 1
+ 127 13100
= 13108 13109
spec 3448 1570 3449
spec 13110 5 13111
subst 13087 13096 13089 13107 13112
subst 13087 13089 13033 13094 13113
refl 13082
law 13115
subst 13086 13081 13033 13114 13116
+ 13054 1
+ 13052 13108
= 13118 13119
* 255 255
* 142 13121
* 17 13122
+ 13123 5
+ 13124 1
+ 13123 8
= 13125 13126
all 13127
spec 23 13031 1984
spec 13128 13032 13129
spec 13120 5 13130
subst 13080 13082 13034 13117 13131
refl 13075
law 13133
subst 13079 13074 13034 13132 13134
+ 13055 1
+ 5277 13118
= 13136 13137
* 17 5042
+ 13139 5
+ 13140 1
+ 13139 8
= 13141 13142
all 13143
spec 23 5377 1984
spec 13144 13044 13145
spec 13138 5 13146
subst 13073 13075 13035 13135 13147
refl 13068
law 13149
subst 13072 13067 13035 13148 13150
+ 13056 1
+ 13049 13136
= 13152 13153
* 17 1791
+ 13155 5
+ 13156 1
+ 13155 8
= 13157 13158
all 13159
spec 23 13028 1984
spec 13160 13045 13161
spec 13154 5 13162
subst 13066 13068 13036 13151 13163
refl 13061
law 13165
subst 13065 13060 13036 13164 13166
+ 13057 1
+ 2334 13152
= 13168 13169
+ 13095 1
+ 1570 8
= 13171 13172
all 13173
spec 23 64 1984
spec 13174 13046 13175
spec 13170 5 13176
subst 13059 13061 13037 13167 13177
= 13041 42
= 13040 1
+ 5377 17
+ 64 13181
* 13182 3366
+ 5277 127
+ 2334 13184
* 13185 3421
= 13186 1
+ 64 13028
+ 13188 13045
+ 2334 13049
+ 13190 1
+ 2334 13071
= 13191 13192
spec 13174 13028 13175
spec 13193 13045 13194
* 64 3366
* 13181 3366
+ 13196 13197
* 2334 3421
* 13184 3421
+ 13199 13200
= 13201 1
+ 13188 13197
+ 13190 13200
= 13204 13191
= 13200 1
+ 5377 13031
+ 13207 13032
+ 5277 13052
+ 13209 1
+ 5277 13085
= 13210 13211
spec 13144 13031 13145
spec 13212 13032 13213
* 5377 3366
* 17 3366
+ 13215 13216
* 5277 3421
* 127 3421
+ 13218 13219
= 13220 1
+ 13207 13216
+ 13209 13219
= 13223 13210
= 13219 1
+ 4819 1570
* 127 51
+ 13227 1788
= 13228 13101
refl 13226
law 13230
subst 13229 4819 17 4820 13231
* 127 371
+ 13227 701
= 13233 13234
= 3939 3944
all 13236
spec 74 17 1984
spec 13237 51 13238
spec 13235 127 13239
subst 13225 13226 13032 13232 13240
refl 13222
law 13242
subst 13224 13216 13032 13241 13243
+ 1 13219
= 13220 13245
= 13218 1
* 5377 51
* 5377 127
+ 13248 13249
* 5277 51
* 5277 142
+ 13251 13252
= 13253 1
+ 5377 13249
+ 5277 13252
= 13256 13078
= 13252 1
* 1570 127
* 1 13259
* 1788 142
* 5 13261
= 13262 59
spec 5446 127 5447
refl 13260
law 13265
subst 13263 13259 13030 13264 13266
* 5277 1
* 5 5444
= 13268 13269
spec 85 1570 5394
spec 13270 127 13271
subst 13258 13260 13031 13267 13272
refl 13255
law 13274
subst 13257 13249 13031 13273 13275
+ 1 13252
= 13253 13277
spec 53 5377 1984
refl 13250
law 13280
subst 13278 13248 5377 13279 13281
subst 13254 13255 13207 13276 13282
* 5277 371
+ 13251 13268
= 13284 13285
* 13139 8
* 13139 5
* 13139 1
+ 13288 13289
= 13287 13290
all 13291
spec 74 5377 1984
spec 13292 51 13293
spec 13286 127 13294
subst 13247 13250 13207 13283 13295
refl 13217
law 13297
subst 13246 13215 13207 13296 13298
subst 13221 13222 13208 13244 13299
* 13184 1
+ 13268 701
= 13301 13302
* 13140 1
+ 13289 59
= 13304 13305
all 13306
spec 80 5377 1984
spec 13307 17 13308
spec 13303 3366 13309
subst 13206 13217 13208 13300 13310
subst 13206 13208 13045 13214 13311
refl 13203
law 13313
subst 13205 13197 13045 13312 13314
+ 1 13200
= 13201 13316
= 13199 1
* 64 51
* 64 127
+ 13319 13320
* 2334 51
* 2334 142
+ 13322 13323
= 13324 1
+ 64 13320
+ 2334 13323
= 13327 13064
* 2334 1
* 5 70
= 13329 13330
spec 85 5 5394
spec 13331 127 13332
refl 13326
law 13334
subst 13328 13320 13028 13333 13335
+ 1 13323
= 13324 13337
spec 53 64 1984
refl 13321
law 13340
subst 13338 13319 64 13339 13341
subst 13325 13326 13188 13336 13342
* 2334 371
+ 13322 13329
= 13344 13345
* 1570 8
* 1570 5
+ 13348 5416
= 13347 13349
all 13350
spec 74 64 1984
spec 13351 51 13352
spec 13346 127 13353
subst 13318 13321 13188 13343 13354
refl 13198
law 13356
subst 13317 13196 13188 13355 13357
subst 13202 13203 13189 13315 13358
* 13185 1
+ 13329 13301
= 13360 13361
* 13095 1
+ 5416 59
= 13363 13364
all 13365
spec 80 64 1984
spec 13366 13181 13367
spec 13362 3366 13368
subst 13187 13198 13189 13359 13369
subst 13187 13189 13047 13195 13370
* 13182 276
* 13185 253
= 13373 13360
= 253 1
= 1 3433
= 3433 1
= 12609 208
refl 3400
law 13379
subst 13378 2900 127 6019 13380
addS 127 0
law 13382
subst 13377 3400 276 13381 13383
refl 3396
law 13385
subst 13376 3396 276 13384 13386
subst 13375 3396 3366 3727 13387
refl 13372
law 13389
subst 13374 276 3366 13388 13390
* 1 253
= 13040 13392
= 13039 1
+ 64 5377
+ 13395 17
+ 2334 5277
+ 13397 1
+ 2334 13078
= 13398 13399
spec 13174 5377 13175
spec 13400 17 13401
= 13039 2238
= 13038 1
* 1 13088
* 5 25
+ 2334 59
= 13406 13407
spec 73 5 12492
spec 13408 1570 13409
= 13038 59
= 1434 1
= 1434 42
refl 839
law 13414
subst 13413 757 1570 5386 13415
subst 13412 13095 13088 13104 13416
refl 842
law 13418
subst 13411 839 13088 13417 13419
subst 13404 13405 13395 13410 13420
refl 843
law 13422
subst 13403 842 13395 13421 13423
subst 13394 13396 13182 13402 13424
refl 844
law 13426
subst 13393 843 13182 13425 13427
subst 13180 13372 13183 13391 13428
subst 13180 13183 13047 13371 13429
refl 845
law 13431
subst 13179 844 13047 13430 13432
subst 13043 13048 13037 13178 13433
subst 13042 845 13037 13434 13432
+ 13031 13088
+ 5377 13436
+ 13028 13437
+ 64 13438
+ 17 13439
+ 17 1788
+ 13052 13441
+ 5277 13442
+ 13049 13443
+ 2334 13444
+ 127 13445
= 13446 1
+ 17 13438
+ 64 13448
+ 127 13444
+ 2334 13450
= 13451 13064
= 13450 1
+ 17 13437
+ 13028 13454
+ 127 13443
+ 13049 13456
= 13457 13071
= 13456 1
+ 17 13436
+ 5377 13460
+ 127 13442
+ 5277 13462
= 13463 13078
= 13462 1
+ 13031 13089
+ 127 13441
+ 13052 13467
= 13468 13085
refl 13466
law 13470
subst 13469 13089 13033 13094 13471
+ 127 13085
+ 13052 128
= 13473 13474
spec 3429 13031 3430
spec 13475 13088 13476
subst 13465 13466 13034 13472 13477
refl 13461
law 13479
subst 13464 13460 13034 13478 13480
+ 127 13078
+ 5277 128
= 13482 13483
spec 3429 5377 3430
spec 13484 13436 13485
subst 13459 13461 13035 13481 13486
refl 13455
law 13488
subst 13458 13454 13035 13487 13489
+ 127 13071
+ 13049 128
= 13491 13492
spec 3429 13028 3430
spec 13493 13437 13494
subst 13453 13455 13036 13490 13495
refl 13449
law 13497
subst 13452 13448 13036 13496 13498
+ 127 13064
+ 2334 128
= 13500 13501
spec 3429 64 3430
spec 13502 13438 13503
subst 13447 13449 13037 13499 13504
= 13026 128
= 13025 1
+ 1 2261
+ 51 13508
* 13509 13088
+ 5 5000
+ 51 13511
* 13512 13441
= 13513 1
+ 13028 13207
+ 64 13515
+ 13088 13516
+ 13049 13209
+ 2334 13518
+ 13441 13519
= 13520 1
+ 13031 1570
+ 5377 13522
+ 13028 13523
+ 64 13524
+ 5 13525
+ 13052 1788
+ 5277 13527
+ 13049 13528
+ 2334 13529
+ 17 13530
= 13531 1
+ 5 13524
+ 64 13533
+ 17 13529
+ 2334 13535
= 13536 13064
= 13535 1
+ 5 13523
+ 13028 13539
+ 17 13528
+ 13049 13541
= 13542 13071
= 13541 1
+ 5 13522
+ 5377 13545
+ 17 13527
+ 5277 13547
= 13548 13078
+ 17 13085
+ 13052 25
= 13550 13551
spec 12677 13031 12678
spec 13552 1570 13553
refl 13546
law 13555
subst 13549 13545 13436 13554 13556
+ 17 13078
+ 5277 25
= 13558 13559
spec 12677 5377 12678
spec 13560 13522 13561
subst 13544 13546 13437 13557 13562
refl 13540
law 13564
subst 13543 13539 13437 13563 13565
+ 17 13071
+ 13049 25
= 13567 13568
spec 12677 13028 12678
spec 13569 13523 13570
subst 13538 13540 13438 13566 13571
refl 13534
law 13573
subst 13537 13533 13438 13572 13574
+ 17 13064
+ 2334 25
= 13576 13577
spec 12677 64 12678
spec 13578 13524 13579
subst 13532 13534 13439 13575 13580
+ 1570 13516
+ 5 13582
+ 1788 13519
+ 17 13584
= 13585 25
= 13584 1
+ 1570 13515
+ 64 13588
+ 1788 13518
+ 2334 13590
= 13591 13064
= 13590 1
+ 1570 13207
+ 13028 13594
+ 1788 13209
+ 13049 13596
= 13597 13071
= 13596 1
+ 1570 13031
+ 5377 13600
+ 1788 13052
+ 5277 13602
= 13603 13078
spec 13102 13031 13103
refl 13601
law 13606
subst 13604 13600 13522 13605 13607
+ 1788 13078
+ 5277 13100
= 13609 13610
+ 5042 8
+ 5042 1
+ 5 13613
= 13612 13614
all 13615
spec 34 1570 1984
spec 13616 5377 13617
spec 13611 13031 13618
subst 13599 13601 13523 13608 13619
refl 13595
law 13621
subst 13598 13594 13523 13620 13622
+ 1788 13071
+ 13049 13100
= 13624 13625
spec 13616 13028 13617
spec 13626 13207 13627
subst 13593 13595 13524 13623 13628
refl 13589
law 13630
subst 13592 13588 13524 13629 13631
+ 1788 13064
+ 2334 13100
= 13633 13634
spec 13616 64 13617
spec 13635 13515 13636
subst 13587 13589 13525 13632 13637
refl 13583
law 13639
subst 13586 13582 13525 13638 13640
+ 13441 1
+ 17 13100
= 13642 13643
spec 12348 1570 12349
spec 13644 13516 13645
subst 13521 13583 13526 13641 13646
subst 13521 13526 13439 13581 13647
* 51 13088
* 13508 13088
+ 13649 13650
* 51 13441
* 13511 13441
+ 13652 13653
= 13654 1
+ 13088 13650
+ 13441 13653
= 13657 13642
= 13653 1
+ 13028 13031
+ 13395 13660
+ 13049 13052
+ 13397 13662
= 13663 1
+ 5377 13660
+ 64 13665
+ 5277 13662
+ 2334 13667
= 13668 13064
+ 5277 13071
+ 13049 13078
= 13670 13671
+ 13139 1
+ 5 13673
= 13142 13674
all 13675
spec 34 5377 1984
spec 13676 13028 13677
spec 13672 13031 13678
refl 13666
law 13680
subst 13669 13665 13515 13679 13681
spec 13400 13660 13401
subst 13664 13666 13516 13682 13683
* 2261 13088
+ 13405 13685
* 5 13441
* 5000 13441
+ 13687 13688
= 13689 1
+ 13395 13685
+ 13397 13688
= 13692 13398
= 13688 1
* 2261 5
* 2261 1570
+ 13695 13696
* 5000 17
* 5000 1788
+ 13698 13699
= 13700 1
+ 13028 13696
+ 13049 13699
= 13703 13071
= 13699 1
* 127 1570
* 1 13706
* 142 1788
* 5 13708
= 13709 59
= 13708 1
* 757 127
* 1433 142
= 13713 5298
refl 13712
law 13715
subst 13714 757 1570 5386 13716
= 1 13713
* 142 701
= 5364 13719
spec 5311 17 5312
spec 13720 127 13721
subst 13718 13712 13706 13722 13716
subst 13711 13712 13259 13717 13723
subst 13711 13259 13030 13264 13724
refl 13707
law 13726
subst 13710 13706 13030 13725 13727
spec 5393 1570 5395
subst 13705 13707 13031 13728 13729
refl 13702
law 13731
subst 13704 13696 13031 13730 13732
+ 1 13699
= 13700 13734
= 13698 1
* 1 163
* 5 161
= 13738 59
refl 13737
law 13740
subst 13739 163 2227 5301 13741
spec 5393 5 5395
subst 13736 13737 13028 13742 13743
refl 13697
law 13745
subst 13735 13695 13028 13744 13746
subst 13701 13702 13660 13733 13747
* 5000 25
+ 13698 5391
= 13749 13750
* 1560 8
* 1560 5
* 1560 1
+ 13753 13754
= 13752 13755
all 13756
spec 74 2261 1984
spec 13757 5 13758
spec 13751 1570 13759
subst 13694 13697 13660 13748 13760
refl 13691
law 13762
subst 13693 13685 13660 13761 13763
+ 1 13688
= 13689 13765
refl 13686
law 13767
subst 13766 13405 13395 13410 13768
subst 13690 13691 13661 13764 13769
* 13511 1
+ 59 5391
= 13771 13772
spec 79 2261 12518
spec 13773 13088 13774
subst 13659 13686 13661 13770 13775
subst 13659 13661 13516 13684 13776
refl 13656
law 13778
subst 13658 13650 13516 13777 13779
+ 1 13653
= 13654 13781
= 13652 1
* 51 1570
+ 372 13784
* 51 1788
+ 2242 13786
= 13787 1
+ 5 13784
+ 17 13786
= 13790 25
spec 56 1570 1984
refl 13789
law 13793
subst 13791 13784 1570 13792 13794
+ 1 13786
= 13787 13796
refl 13785
law 13798
subst 13797 372 5 2351 13799
subst 13788 13789 13088 13795 13800
* 51 25
+ 2242 55
= 13802 13803
* 51 8
+ 372 55
= 13805 13806
all 13807
spec 74 51 1984
spec 13808 5 13809
spec 13804 1570 13810
subst 13783 13785 13088 13801 13811
refl 13651
law 13813
subst 13782 13649 13088 13812 13814
subst 13655 13656 13517 13780 13815
* 13512 1
+ 55 13771
= 13817 13818
spec 2255 13508 2256
spec 13819 13088 13820
subst 13514 13651 13517 13816 13821
subst 13514 13517 13439 13648 13822
* 13509 839
* 13512 1434
= 13825 13817
refl 13824
law 13827
subst 13826 839 13088 13417 13828
* 1 1434
= 13025 13830
= 966 1
+ 13508 51
+ 13511 51
= 13834 1
+ 51 2261
+ 1 13836
spec 3720 2261 3722
+ 2261 51
+ 1 13839
+ 5000 51
+ 5 13841
= 13842 8
+ 5000 1
+ 1 5000
= 13844 13845
spec 15 2261 1984
spec 13846 51 13847
refl 13840
law 13849
subst 13843 13839 13836 13848 13850
+ 13511 1
+ 5 13844
= 13852 13853
spec 22 2261 3733
spec 13854 51 13855
subst 13835 13840 13837 13851 13856
subst 13835 13837 13509 13838 13857
s 13508
= 1 13834
+ 13508 0
s 13861
+ 13511 0
s 13863
= 13864 208
add0 13508
law 13866
refl 13862
law 13868
subst 13865 13861 13508 13867 13869
addS 13508 0
law 13871
subst 13835 13862 13859 13870 13872
refl 13833
law 13874
subst 13860 13833 13859 13873 13875
= 966 208
= 261 1
* 3366 1
* 3421 5
= 13880 1
+ 55 701
+ 372 1337
= 13883 1
+ 1 701
+ 5 1337
= 13886 8
refl 13885
law 13888
subst 13887 701 2261 5400 13889
+ 1 1337
= 13883 13891
refl 13882
law 13893
subst 13892 55 1 12960 13894
subst 13884 13885 13508 13890 13895
* 3421 1
+ 55 1339
= 13897 13898
spec 2255 127 2256
spec 13899 1 13900
subst 13881 13882 13508 13896 13901
= 261 64
refl 281
law 13904
subst 13903 276 3366 13388 13905
subst 13878 13879 13508 13902 13906
refl 838
law 13908
subst 13877 281 13508 13907 13909
subst 13832 13859 13833 13876 13910
subst 13832 13833 13509 13858 13911
refl 840
law 13913
subst 13831 838 13509 13912 13914
subst 13507 13824 13510 13829 13915
subst 13507 13510 13439 13823 13916
refl 841
law 13918
subst 13506 840 13439 13917 13919
subst 13027 13440 13037 13505 13920
subst 13027 13037 845 13435 13921
gen 13922
gen 13923
gen 13924
gen 13925
mp 850 13024 13926
intro 13927
imp 819 11810
all 13929
imp 13930 89
all 13931
imp 13932 89
imp 219 13933
all 13934
spec 13934 1 1984
spec 107 1 1984
mp 107 13936 13937
intro 13938
imp 293 11810
all 13940
imp 13941 89
all 13942
imp 13943 89
imp 249 13944
imp 13934 13945
all 13946
= 7 0
imp 13948 89
all 13949
imp 13950 89
imp 13951 828
all 13952
imp 13953 89
all 13954
imp 13955 89
imp 112 13956
ind 13934
s 2231
* 13959 1
* 309 0
s 13961
= 13960 13962
imp 13963 89
all 13964
imp 13965 89
imp 13951 13966
all 13967
spec 13954 0 1984
spec 196 1 1984
imp 112 201
imp 390 13971
spec 5613 0 5614
spec 13972 1 13973
mp 13951 13974 1984
mp 112 13975 6766
mp 195 13970 13976
intro 13977
dne 13978
intro 13979
gen 13980
mp 13968 13969 13981
intro 13982
intro 13983
mp 13957 13958 13984
spec 11752 5 11753
mp 117 13986 11755
mp 249 13987 1984
mp 219 1984 13988
* 11246 17
s 13990
= 11820 13991
imp 13992 89
all 13993
imp 13994 89
imp 5594 13995
all 13996
imp 13997 89
all 13998
imp 13999 89
= 2063 12020
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
all 14005
* 890 5
= 14007 12032
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 1401 14014
imp 11966 14015
imp 11244 14016
imp 5670 14017
imp 6542 395
imp 692 14019
all 14020
* 985 5
s 12058
= 14022 14023
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 249 14030
imp 5581 14031
imp 14021 14032
imp 5699 14033
all 14034
imp 772 510
imp 692 14036
all 14037
* 1017 5
* 10509 1
s 14040
= 14039 14041
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
imp 249 14048
imp 779 14049
imp 14038 14050
imp 5737 14051
all 14052
all 14053
spec 800 127 1984
spec 14054 17 14055
spec 14035 17 14056
spec 14018 5 14057
mp 768 14058 1984
mp 775 14059 1984
spec 107 17 1984
mp 5479 14060 14061
mp 1038 14062 1984
* 12163 17
s 14064
= 12191 14065
imp 14066 89
all 14067
imp 14068 89
imp 8736 14069
all 14070
imp 14071 89
all 14072
imp 14073 89
= 7 501
imp 14075 89
all 14076
imp 14077 89
* 11503 1
* 11534 17
s 14080
= 14079 14081
imp 14082 89
all 14083
imp 14084 89
imp 14078 14085
all 14086
imp 14087 89
all 14088
imp 14089 89
* 142 14065
+ 14091 17
* 12163 14092
s 14093
= 12191 14094
imp 14095 89
all 14096
imp 14097 89
imp 8736 14098
all 14099
* 17 12020
+ 14101 1
spec 14088 14102 1984
* 1017 1
= 14104 5
imp 14105 89
all 14106
imp 14107 89
s 12267
* 11874 14109
* 127 14109
+ 14111 5
* 11246 14112
s 14113
= 1 14094
* 12163 1
s 14116
* 142 14117
+ 14118 1
* 12163 14119
s 14120
* 12165 14117
= 14121 14122
* 11534 1
s 14124
* 5 14125
+ 14126 1
* 11534 14127
s 14128
* 11534 5
s 14130
* 14131 14125
= 14129 14132
all 14133
spec 811 11246 1984
spec 14134 127 14135
spec 14123 5 14136
refl 14114
law 14138
subst 14115 14114 14110 14137 14139
imp 5928 89
* 12165 14065
= 12191 14142
imp 14143 89
all 14144
imp 14145 89
* 11534 255
s 14147
= 14104 14148
imp 14149 89
all 14150
imp 14151 89
* 14148 5
= 14104 14153
imp 14154 89
all 14155
imp 14156 89
imp 14152 14157
= 12115 17
imp 14159 89
all 14160
imp 14161 89
= 12115 69
imp 14163 89
all 14164
imp 14165 89
imp 14162 14166
all 14167
* 208 500
s 14169
spec 712 14170 1984
spec 14168 11874 14171
spec 14158 14109 14172
= 14079 14148
imp 14174 89
all 14175
imp 14176 89
imp 6073 14177
spec 14178 1 1984
spec 225 1 1984
spec 224 142 14180
spec 714 142 5595
mp 8736 14182 1984
mp 10655 14181 14183
mp 14141 14184 1984
mp 1442 14179 14185
mp 12195 14173 14186
mp 14146 1984 14187
intro 14188
* 11534 127
s 14190
* 14148 14191
= 14079 14192
imp 14193 89
all 14194
imp 14195 89
subst 1153 1 142 1984 6836
* 501 506
s 14198
* 14199 1
= 14200 5
imp 14201 89
all 14202
imp 14203 89
* 14109 11874
= 1 14142
* 12165 1
* 1 12165
= 14207 14208
spec 66 11874 1984
spec 14209 14109 14210
refl 14110
law 14212
subst 14206 14110 14205 14211 14213
* 10479 1
= 14215 14065
imp 14216 89
all 14217
imp 14218 89
= 14200 14191
imp 14220 89
all 14221
imp 14222 89
* 14191 5
= 14200 14224
imp 14225 89
all 14226
imp 14227 89
imp 14223 14228
* 1115 555
s 14230
* 14231 1
= 14232 17
imp 14233 89
all 14234
imp 14235 89
= 14232 69
imp 14237 89
all 14238
imp 14239 89
imp 14236 14240
all 14241
spec 712 10451 1984
spec 14242 14109 14243
spec 14229 11874 14244
* 10451 17
= 14246 14109
spec 14217 17 1984
mp 14247 14248 1984
intro 14249
mp 14219 14245 14250
subst 14204 14205 14110 14214 14251
subst 14196 142 1 14197 14252
mp 14146 1984 14253
intro 14254
mp 14141 14189 14255
intro 14256
dne 14257
subst 14108 14110 14114 14140 14258
intro 14259
gen 14260
mp 14100 14103 14261
intro 14262
mp 14090 1984 14263
intro 14264
gen 14265
mp 14003 1984 14266
intro 14267
dne 14268
mp 14074 1984 14269
intro 14270
gen 14271
mp 14006 14063 14272
intro 14273
dne 14274
mp 14000 1984 14275
intro 14276
gen 14277
mp 13932 13989 14278
intro 14279
dne 14280
intro 14281
intro 14282
gen 14283
mp 13947 13985 14284
mp 13935 13939 14285
intro 14286
intro 14287
gen 14288
gen 14289
mp 837 13928 14290
intro 14291
s 163
* 17 14293
+ 14294 5
* 127 14295
s 14296
= 14297 1
* 17 17
* 5 14299
* 1 14300
+ 2224 2334
+ 14301 14302
+ 51 14303
s 757
* 14305 14293
= 1 14306
= 14306 1
+ 51 2334
+ 51 2224
* 14309 14310
+ 51 1570
+ 51 2227
* 14312 14313
= 14314 1
+ 14301 2334
+ 14310 14316
* 5 13030
+ 14318 1570
+ 14313 14319
= 14320 1
+ 2224 14316
+ 51 14322
+ 2227 14319
+ 51 14324
= 14325 371
+ 14318 1
+ 2227 14327
+ 2227 1
+ 14318 14329
= 14328 14330
+ 1565 8
+ 1565 1
+ 5 14333
= 14332 14334
all 14335
spec 34 2224 1984
spec 14336 14301 14337
spec 14331 2334 14338
refl 14323
law 14340
subst 14326 14322 14303 14339 14341
+ 14313 1
+ 51 14329
= 14343 14344
+ 2235 1
= 14346 3719
all 14347
spec 23 51 1984
spec 14348 2224 14349
spec 14345 14316 14350
subst 14321 14323 14304 14342 14351
* 51 14310
* 2334 14310
+ 14353 14354
* 51 14313
* 1570 14313
+ 14356 14357
= 14358 1
+ 14310 14354
+ 14313 14357
= 14361 14343
= 14357 1
+ 2334 14301
+ 1570 1
+ 1 1570
= 14365 14366
spec 15 2334 1984
spec 14367 14301 14368
* 2334 2224
+ 13322 14370
* 1570 51
* 1570 2227
+ 14372 14373
= 14374 1
+ 2334 14370
+ 1570 14373
= 14377 14365
= 14373 1
* 1 14299
* 5 14380
* 5 13029
* 17 14382
= 14383 1
* 64 14299
spec 13331 14299 13332
* 59 14299
* 69 13029
* 1 13029
= 14388 14389
= 70 2224
spec 66 5 1984
spec 14391 1 14392
refl 14387
law 14394
subst 14390 59 64 14393 14395
= 1 14388
spec 5292 1 5293
spec 84 14299 14398
subst 14397 14387 14381 14399 14395
subst 14384 14387 14385 14396 14400
subst 14384 14385 14301 14386 14401
* 17 2224
* 5 14403
* 127 2227
* 17 14405
= 14406 70
= 14405 1
* 2224 17
spec 5423 17 5424
* 70 17
* 163 127
= 14412 2261
refl 14411
law 14414
subst 14413 70 2224 4902 14415
= 1 14412
spec 5291 17 5434
subst 14417 14411 14403 14418 14415
subst 14408 14411 14409 14416 14419
subst 14408 14409 14380 14410 14420
refl 14404
law 14422
subst 14407 14403 14380 14421 14423
spec 7480 2224 7481
subst 14379 14404 14381 14424 14425
subst 14379 14381 14301 14402 14426
refl 14376
law 14428
subst 14378 14370 14301 14427 14429
+ 1 14373
= 14374 14431
spec 53 2334 1984
refl 14371
law 14434
subst 14432 13322 2334 14433 14435
subst 14375 14376 14364 14430 14436
* 1570 371
+ 14372 5416
= 14438 14439
* 1788 8
+ 5279 5444
= 14441 14442
all 14443
spec 74 2334 1984
spec 14444 51 14445
spec 14440 2224 14446
subst 14363 14371 14364 14437 14447
subst 14363 14364 14316 14369 14448
refl 14360
law 14450
subst 14362 14354 14316 14449 14451
+ 1 14357
= 14358 14453
= 14356 1
* 51 51
* 51 2224
+ 14456 14457
* 51 2227
+ 14456 14459
= 14460 1
+ 51 14457
+ 51 14459
= 14463 371
spec 56 2224 1984
refl 14462
law 14466
subst 14464 14457 2224 14465 14467
+ 1 14459
= 14460 14469
spec 56 51 1984
refl 14458
law 14472
subst 14470 14456 51 14471 14473
subst 14461 14462 14310 14468 14474
* 51 371
+ 14456 55
= 14476 14477
spec 13808 51 13809
spec 14478 2224 14479
subst 14455 14458 14310 14475 14480
refl 14355
law 14482
subst 14454 14353 14310 14481 14483
subst 14359 14360 14317 14452 14484
* 14312 1
+ 55 5416
= 14486 14487
spec 2255 2334 2256
spec 14488 14310 14489
subst 14315 14355 14317 14485 14490
subst 14315 14317 14304 14352 14491
* 14309 802
* 14312 14293
= 14494 14486
= 14293 1
+ 2224 51
= 14329 2246
spec 15 2224 1984
spec 14498 51 14499
s 2224
+ 2227 51
= 1 14502
= 14502 1
+ 2224 0
s 14505
+ 2227 0
s 14507
= 14508 208
add0 2224
law 14510
refl 14506
law 14512
subst 14509 14505 2224 14511 14513
addS 2224 0
law 14515
subst 14504 14506 14501 14514 14516
refl 14497
law 14518
subst 14503 14497 14501 14517 14519
= 14293 208
refl 802
law 14522
subst 14521 70 2224 4902 14523
subst 14496 14501 14497 14520 14524
subst 14496 14497 14310 14500 14525
refl 14493
law 14527
subst 14495 802 14310 14526 14528
* 1 14293
= 14306 14530
= 14305 1
+ 2334 51
spec 14367 51 14368
s 2334
+ 1570 51
= 1 14536
= 14536 1
+ 2334 0
s 14539
+ 1570 0
s 14541
= 14542 208
add0 2334
law 14544
refl 14540
law 14546
subst 14543 14539 2334 14545 14547
addS 2334 0
law 14549
subst 14538 14540 14535 14548 14550
refl 14533
law 14552
subst 14537 14533 14535 14551 14553
= 14305 208
refl 807
law 14556
subst 14555 69 2334 4652 14557
subst 14532 14535 14533 14554 14558
subst 14532 14533 14309 14534 14559
refl 808
law 14561
subst 14531 807 14309 14560 14562
subst 14308 14493 14311 14529 14563
subst 14308 14311 14304 14492 14564
subst 14307 808 14304 14565 14562
+ 14303 51
+ 2227 1570
+ 14318 14568
+ 14569 51
= 14570 1
+ 51 14302
+ 14301 14572
+ 14318 371
+ 51 14327
= 14574 14575
* 17 13051
+ 14577 8
+ 14577 1
+ 5 14579
= 14578 14580
all 14581
spec 34 14301 1984
spec 14582 51 14583
spec 14576 14302 14584
+ 14302 51
+ 14301 14586
+ 14568 51
+ 14318 14588
= 14589 14327
= 14588 1
+ 2224 14309
+ 2227 371
= 14593 14344
spec 14336 51 14337
spec 14594 2334 14595
+ 2224 14533
+ 2227 14536
= 14598 14329
refl 14597
law 14600
subst 14599 14533 14309 14534 14601
+ 14568 1
+ 2227 14365
= 14603 14604
+ 1565 5
+ 14606 1
= 14607 14332
all 14608
spec 23 2224 1984
spec 14609 2334 14610
spec 14605 51 14611
subst 14591 14597 14592 14602 14612
subst 14591 14592 14572 14596 14613
refl 14587
law 14615
subst 14590 14586 14572 14614 14616
+ 14569 1
+ 14318 14603
= 14618 14619
+ 14577 5
+ 14621 1
= 14622 14578
all 14623
spec 23 14301 1984
spec 14624 14302 14625
spec 14620 51 14626
subst 14571 14587 14573 14617 14627
subst 14571 14573 14304 14585 14628
s 14303
= 1 14570
+ 14303 0
s 14632
+ 14569 0
s 14634
= 14635 208
add0 14303
law 14637
refl 14633
law 14639
subst 14636 14632 14303 14638 14640
addS 14303 0
law 14642
subst 14571 14633 14630 14641 14643
refl 14567
law 14645
subst 14631 14567 14630 14644 14646
= 14297 208
= 14296 1
* 1 2334
+ 14650 5
+ 1 14651
* 17 14652
* 5 1570
+ 14654 17
+ 5 14655
* 127 14656
= 14657 1
* 17 14651
+ 70 14659
* 127 14655
+ 163 14661
= 14662 1
+ 2224 14659
+ 2227 14661
= 14665 14329
= 14661 1
* 17 14650
+ 14668 69
* 127 14654
+ 14670 757
= 14671 1
+ 14301 69
+ 14318 757
= 14674 14327
refl 14673
law 14676
subst 14675 69 2334 4652 14677
+ 1 757
= 14671 14679
= 14670 1
* 17 2334
* 1 14682
* 5 13706
= 14684 59
= 13706 1
* 2334 17
spec 7480 17 7481
* 69 17
= 13712 2261
refl 14689
law 14691
subst 14690 69 2334 4652 14692
= 1 13712
spec 7490 17 7491
subst 14694 14689 14682 14695 14692
subst 14686 14689 14687 14693 14696
subst 14686 14687 14300 14688 14697
refl 14683
law 14699
subst 14685 14682 14300 14698 14700
* 2224 2334
spec 5423 2334 5424
* 70 2334
* 163 1570
= 14705 5377
refl 14704
law 14707
subst 14706 70 2224 4902 14708
= 1 14705
spec 5291 2334 5434
subst 14710 14704 14668 14711 14708
subst 14681 14704 14702 14709 14712
subst 14681 14702 14683 14703 14713
subst 14681 14683 14301 14701 14714
refl 14669
law 14716
subst 14680 14668 14301 14715 14717
subst 14672 14673 14316 14678 14718
+ 14654 1
* 127 14720
+ 14670 701
= 14721 14722
spec 13237 14650 13238
spec 14723 5 14724
subst 14667 14669 14316 14719 14725
refl 14664
law 14727
subst 14666 14659 14316 14726 14728
+ 1 14661
= 14662 14730
refl 14660
law 14732
subst 14731 70 2224 4902 14733
subst 14663 14664 14322 14729 14734
spec 13237 1 13238
spec 12454 14651 14736
subst 14658 14660 14322 14735 14737
subst 14658 14322 14303 14339 14738
= 14296 701
= 14295 1
+ 14651 1
+ 14655 5
= 14743 1
+ 14650 13
+ 14654 8
+ 5 14720
= 14746 14747
* 17 1788
+ 14749 8
+ 14749 1
+ 5 14751
= 14750 14752
all 14753
spec 34 14650 1984
spec 14754 1 14755
spec 14748 5 14756
+ 14650 8
+ 14654 18
= 14759 14720
refl 14758
law 14761
subst 14760 8 13 8186 14762
+ 14655 1
+ 14654 25
= 14764 14765
+ 14749 5
+ 14767 1
= 14768 14750
all 14769
spec 23 14650 1984
spec 14770 5 14771
spec 14766 1 14772
subst 14744 14758 14745 14763 14773
subst 14744 14745 14652 14757 14774
= 14295 13
= 14294 1
* 5 14310
* 17 14313
= 14779 1
+ 5 14650
spec 2344 14650 2345
* 5 2224
+ 12439 14783
* 17 2227
+ 4819 14785
= 14786 1
+ 5 14783
+ 17 14785
= 14789 25
= 14785 1
* 64 17
spec 13331 17 13332
* 59 17
* 69 127
= 14795 2261
refl 14794
law 14797
subst 14796 59 64 14393 14798
= 1 14795
spec 84 17 14398
subst 14800 14794 14783 14801 14798
subst 14791 14794 14792 14799 14802
subst 14791 14792 14650 14793 14803
refl 14788
law 14805
subst 14790 14783 14650 14804 14806
+ 1 14785
= 14786 14808
refl 14784
law 14810
subst 14809 12439 5 12464 14811
subst 14787 14788 14781 14807 14812
spec 12471 2224 12472
subst 14780 14784 14781 14813 14814
subst 14780 14781 14651 14782 14815
= 14294 70
refl 803
law 14818
subst 14817 802 14310 14526 14819
subst 14777 14778 14651 14816 14820
refl 804
law 14822
subst 14776 803 14651 14821 14823
subst 14741 14742 14652 14775 14824
refl 805
law 14826
subst 14740 804 14652 14825 14827
subst 14649 14653 14303 14739 14828
refl 806
law 14830
subst 14648 805 14303 14829 14831
subst 14298 14630 14567 14647 14832
subst 14298 14567 14304 14629 14833
subst 14298 14304 808 14566 14834
gen 14835
gen 14836
gen 14837
mp 812 14292 14838
intro 14839
* 9541 5
* 10451 1
s 14842
= 14841 14843
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
= 58 255
imp 14851 89
all 14852
spec 11243 208 1984
spec 475 1 1984
mp 475 14854 14855
= 128 142
imp 14857 89
all 14858
imp 14859 89
spec 5602 127 5615
+ 208 5
= 14862 17
spec 817 5 1984
+ 6 17
= 14865 1
+ 51 13
+ 183 5
= 1 14868
= 14868 1
+ 3364 5
= 14871 1
+ 51 18
= 14873 371
refl 3719
law 14875
subst 14874 8 13 8186 14876
+ 3364 1
+ 51 25
= 14878 14879
spec 14348 5 14349
spec 14880 1 14881
subst 14872 3719 14867 14877 14882
= 14868 13
= 183 1
spec 2344 51 2345
= 1 3394
= 3394 1
= 3399 208
refl 2273
law 14890
subst 14889 2272 5 2909 14891
addS 5 0
law 14893
subst 14888 2273 6 14892 14894
refl 2267
law 14896
subst 14887 2267 6 14895 14897
subst 14885 2267 2235 14886 14898
refl 7
law 14900
subst 14884 6 2235 14899 14901
subst 14870 14346 14867 14883 14902
subst 14869 7 14867 14903 14901
+ 371 5
spec 14348 1 14349
spec 14347 5 14906
= 14865 42
refl 14862
law 14909
subst 14908 208 371 2286 14910
subst 14866 14905 14867 14907 14911
subst 14866 14867 7 14904 14912
subst 14866 7 17 1984 14913
mp 14863 14864 14914
intro 14915
mp 819 14861 14916
mp 14860 14917 1984
mp 1401 14856 14918
* 11385 5
s 14215
= 14920 14921
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
* 9541 1
* 9540 9540
* 9540 14930
s 14931
= 14929 14932
imp 14933 89
all 14934
= 371 9540
imp 14936 89
all 14937
imp 14938 89
spec 755 780 1984
= 371 261
imp 14941 89
all 14942
imp 14943 89
imp 692 14944
imp 6483 14945
spec 699 183 1984
spec 14946 255 14947
mp 6479 14948 11997
mp 5699 14949 1984
mp 14939 14940 14950
* 256 506
s 14952
* 14953 5
s 14200
= 14954 14955
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
* 253 17
* 253 11384
* 14963 14964
+ 14965 5
* 11385 14966
= 14967 14921
imp 14968 89
all 14969
imp 14970 89
* 276 9540
* 2137 14972
+ 14973 1
spec 14960 14974 1984
* 9541 14974
* 10451 14973
s 14977
= 14976 14978
spec 14969 14973 1984
= 14967 1
* 9541 14973
+ 14982 14929
* 11385 14965
+ 14984 14920
= 14985 1
+ 14982 14932
* 11384 11384
* 11384 14988
s 14989
+ 14984 14990
= 14991 1
* 889 14973
s 14993
+ 14982 14994
* 10364 14965
s 14996
+ 14984 14997
= 14998 1
+ 9541 889
* 15000 14973
s 15001
+ 11385 10364
* 15003 14965
s 15004
* 1 14965
s 15006
= 15005 15007
= 1 10479
= 10479 1
+ 276 183
* 15011 500
s 15012
+ 253 276
* 15014 391
s 15015
= 15016 1
+ 9540 889
s 15018
= 1 15003
+ 11385 1
+ 11384 1
s 15022
= 15021 15023
spec 11 9540 1984
spec 15024 889 15025
refl 15000
law 15027
subst 15020 15000 15019 15026 15028
= 15016 208
* 15014 1
+ 264 281
= 15031 15032
+ 256 5
* 15034 1
* 256 1
+ 15036 59
= 15035 15037
all 15038
spec 80 276 1984
spec 15039 183 15040
spec 15033 500 15041
refl 15013
law 15043
subst 15030 15012 15018 15042 15044
subst 15017 15019 15000 15029 15045
s 7355
= 10479 15047
+ 276 17
s 15049
= 1 15014
addS 276 17
law 15052
refl 15011
law 15054
subst 15051 15011 15050 15053 15055
= 256 208
+ 253 127
= 1 15058
refl 15049
law 15060
subst 15059 15049 142 1984 15061
refl 253
law 15063
subst 15057 142 15049 15062 15064
subst 12605 15050 15011 15056 15065
refl 10451
law 15067
subst 15048 253 15011 15066 15068
subst 15010 15013 15000 15046 15069
subst 15009 10451 15000 15070 15068
refl 15002
law 15072
subst 15008 15000 10451 15071 15073
+ 14982 14993
s 15075
+ 14984 14996
s 15077
= 15078 208
= 1 15004
* 15003 1
* 11385 1
* 10364 1
+ 15082 15083
= 15081 15084
+ 14953 5
* 15086 1
* 14953 1
+ 15088 59
= 15087 15089
all 15090
spec 80 9541 1984
spec 15091 889 15092
spec 15085 14973 15093
refl 15001
law 15095
subst 15080 15001 15075 15094 15096
refl 15076
law 15098
subst 15079 15075 15001 15097 15099
addS 14982 14993
law 15101
subst 14999 15076 15002 15100 15102
subst 14999 15002 14978 15074 15103
+ 14984 208
= 14991 15105
= 1 14996
= 14996 1
* 183 2137
* 500 14972
* 15109 15110
* 391 14964
* 1 15112
= 15113 14989
* 276 14963
= 1 15115
= 15115 1
* 276 6563
* 276 17
* 253 15119
= 15120 264
refl 15118
law 15122
subst 15121 6563 500 1984 15123
+ 14654 2227
+ 2334 15125
+ 5 15126
= 1 15120
= 15120 1
+ 5 2334
* 3366 15130
* 3421 13032
= 15132 1
+ 15130 15125
+ 13032 1
+ 17 14365
= 15135 15136
spec 12348 2334 12349
spec 15137 15125 15138
* 51 15130
* 127 15130
+ 15140 15141
* 51 13032
* 142 13032
+ 15143 15144
= 15145 1
+ 15130 15141
+ 13032 15144
= 15148 15135
= 15144 1
+ 2227 14654
+ 1 1565
= 14333 15152
spec 15 2227 1984
spec 15153 14654 15154
* 127 2334
+ 163 15156
* 142 1570
+ 161 15158
= 15159 1
+ 2227 15156
+ 1565 15158
= 15162 14333
= 15158 1
* 5 757
* 17 1433
= 15166 70
refl 15165
law 15168
subst 15167 757 1570 5386 15169
* 2227 17
spec 5288 17 5294
* 163 17
* 161 127
= 15174 2261
refl 15173
law 15176
subst 15175 163 2227 5301 15177
= 1 15174
spec 5307 17 5313
subst 15179 15173 15156 15180 15177
subst 15164 15173 15171 15178 15181
subst 15164 15171 15165 15172 15182
subst 15164 15165 14654 15170 15183
refl 15161
law 15185
subst 15163 15156 14654 15184 15186
+ 1 15158
= 15159 15188
refl 15157
law 15190
subst 15189 163 2227 5301 15191
subst 15160 15161 15151 15187 15192
* 142 25
+ 161 1339
= 15194 15195
* 255 8
+ 1304 1306
= 15197 15198
all 15199
spec 74 127 1984
spec 15200 5 15201
spec 15196 2334 15202
subst 15150 15157 15151 15193 15203
subst 15150 15151 15125 15155 15204
refl 15147
law 15206
subst 15149 15141 15125 15205 15207
+ 1 15144
= 15145 15209
= 15143 1
* 51 2334
+ 372 15212
+ 2242 13784
= 15214 1
+ 5 15212
+ 17 13784
= 15217 25
spec 56 2334 1984
refl 15216
law 15220
subst 15218 15212 2334 15219 15221
+ 1 13784
= 15214 15223
refl 15213
law 15225
subst 15224 372 5 2351 15226
subst 15215 15216 15130 15222 15227
spec 13804 2334 13810
subst 15211 15213 15130 15228 15229
refl 15142
law 15231
subst 15210 15140 15130 15230 15232
subst 15146 15147 15134 15208 15233
spec 13899 15130 13900
subst 15133 15142 15134 15234 15235
subst 15133 15134 15127 15139 15236
* 3366 6563
* 3421 15119
= 15239 13897
= 15119 1
* 3364 5
* 3366 17
= 15243 1
+ 372 69
+ 2242 757
= 15246 1
+ 5 69
+ 17 757
= 15249 25
refl 15248
law 15251
subst 15250 69 2334 4652 15252
= 15246 14679
refl 15245
law 15255
subst 15254 372 5 2351 15256
subst 15247 15248 15130 15253 15257
= 13879 13882
spec 2255 17 2256
spec 15259 5 15260
subst 15244 15245 15130 15258 15261
= 15119 2224
refl 6563
law 15264
subst 15263 183 3364 3411 15265
subst 15241 15242 15130 15262 15266
refl 15238
law 15268
subst 15240 6563 15130 15267 15269
* 1 15119
= 15120 15271
subst 15272 276 3366 13388 15123
subst 15129 15238 15131 15270 15273
subst 15129 15131 15127 15237 15274
subst 15128 15118 15127 15275 15123
+ 5 2227
* 3364 15277
+ 17 1565
* 3366 15279
= 15280 1
+ 2334 14654
+ 15277 15282
+ 1570 14749
+ 15279 15284
= 15285 1
+ 2227 15282
+ 5 15287
+ 1565 15284
+ 17 15289
= 15290 25
= 15289 1
+ 2334 15151
+ 1565 14749
+ 1570 15294
= 15295 14365
refl 15293
law 15297
subst 15296 15151 15125 15155 15298
+ 1565 14365
+ 1570 14333
= 15300 15301
+ 1791 8
+ 1791 1
+ 5 15304
= 15303 15305
all 15306
spec 34 2227 1984
spec 15307 2334 15308
spec 15302 14654 15309
subst 15292 15293 15126 15299 15310
refl 15288
law 15312
subst 15291 15287 15126 15311 15313
+ 15279 1
+ 17 14333
= 15315 15316
spec 12348 2227 12349
spec 15317 15282 15318
subst 15286 15288 15127 15314 15319
* 51 15277
* 17 15277
+ 15321 15322
* 51 15279
* 127 15279
+ 15324 15325
= 15326 1
+ 15277 15322
+ 15279 15325
= 15329 15315
= 15325 1
+ 69 14785
* 127 1565
+ 757 15333
= 15334 1
+ 2334 14785
+ 1570 15333
= 15337 14365
= 15333 1
* 2334 127
spec 7480 127 7481
* 757 142
= 15342 5298
refl 14795
law 15344
subst 15343 69 2334 4652 15345
= 1 15342
spec 7490 127 7491
subst 15347 14795 14785 15348 15345
subst 15339 14795 15340 15346 15349
subst 15339 15340 14654 15341 15350
refl 15336
law 15352
subst 15338 14785 14654 15351 15353
+ 1 15333
= 15334 15355
refl 15332
law 15357
subst 15356 69 2334 4652 15358
subst 15335 15336 15282 15354 15359
* 127 25
+ 757 701
= 15361 15362
spec 13237 5 13238
spec 15363 2227 15364
subst 15331 15332 15282 15360 15365
refl 15328
law 15367
subst 15330 15322 15282 15366 15368
+ 1 15325
= 15326 15370
= 15324 1
+ 372 14459
* 51 1565
+ 2242 15374
= 15375 1
+ 5 14459
+ 17 15374
= 15378 25
spec 56 2227 1984
refl 15377
law 15381
subst 15379 14459 2227 15380 15382
+ 1 15374
= 15375 15384
refl 15373
law 15386
subst 15385 372 5 2351 15387
subst 15376 15377 15277 15383 15388
spec 13804 2227 13810
subst 15372 15373 15277 15389 15390
refl 15323
law 15392
subst 15371 15321 15277 15391 15393
subst 15327 15328 15283 15369 15394
spec 15259 15277 15260
subst 15281 15323 15283 15395 15396
subst 15281 15283 15127 15320 15397
* 3364 2137
* 3366 14963
= 15400 13879
= 14963 1
* 3366 5
* 3421 17
= 15404 1
+ 372 163
+ 2242 161
= 15407 1
+ 5 163
+ 17 161
= 15410 25
refl 15409
law 15412
subst 15411 163 2227 5301 15413
+ 1 161
= 15407 15415
refl 15406
law 15417
subst 15416 372 5 2351 15418
subst 15408 15409 15277 15414 15419
spec 13899 5 13900
subst 15405 15406 15277 15420 15421
= 14963 2224
refl 2137
law 15424
subst 15423 276 3366 13388 15425
subst 15402 15403 15277 15422 15426
refl 15399
law 15428
subst 15401 2137 15277 15427 15429
* 1 14963
= 15115 15431
refl 15109
law 15433
subst 15432 183 3364 3411 15434
subst 15117 15399 15278 15430 15435
subst 15117 15278 15127 15398 15436
subst 15117 15127 15118 15276 15437
subst 15117 15118 9540 15124 15438
subst 15116 15109 9540 15439 15434
* 11384 1
= 15441 14989
= 1 15112
= 15112 1
* 500 276
* 15445 9540
* 391 253
* 15447 11384
* 1 11384
= 15448 15449
spec 7356 276 7357
refl 15446
law 15452
subst 15450 15445 9540 15451 15453
= 1 15448
* 15447 1
* 391 264
= 15456 15457
spec 7384 276 7385
spec 15458 9540 15459
subst 15455 15446 15110 15460 15453
subst 15444 15446 14930 15454 15461
refl 15110
law 15463
subst 15443 15110 14930 15462 15464
refl 14931
law 15466
subst 15442 14930 15110 15465 15467
subst 15114 9540 15109 15440 15468
* 14963 1
* 10364 15470
* 15115 4537
= 15471 15472
* 10410 59
* 261 5881
= 15474 15475
all 15476
* 256 17
* 15478 59
* 572 70
= 15479 15480
all 15481
all 15482
spec 763 183 1984
spec 15483 500 15484
spec 15477 2137 15485
spec 15473 14972 15486
subst 15108 15111 14931 15469 15487
refl 14993
law 15489
subst 15107 14993 14931 15488 15490
refl 14987
law 15492
subst 15106 14931 14993 15491 15493
subst 14992 14995 14978 15104 15494
+ 14984 1
= 14985 15496
refl 14983
law 15498
subst 15497 14929 14932 1984 15499
subst 14986 14987 14978 15495 15500
+ 14965 1
* 11385 15502
+ 14984 15082
= 15503 15504
* 14953 8
+ 14954 15088
= 15506 15507
all 15508
spec 74 9541 1984
spec 15509 14973 15510
spec 15505 1 15511
subst 14981 14983 14978 15501 15512
mp 14979 14980 15513
intro 15514
mp 14971 14975 15515
intro 15516
mp 14962 1984 15517
intro 15518
gen 15519
mp 14935 14951 15520
intro 15521
dne 15522
mp 14928 1984 15523
intro 15524
gen 15525
mp 14853 14919 15526
intro 15527
dne 15528
mp 14850 1984 15529
intro 15530
gen 15531
mp 248 1984 15532
intro 15533
dne 15534
intro 15535
intro 15536
intro 15537
intro 15538
gen 15539
gen 15540
gen 15541
gen 15542
mp 801 14840 15543
intro 15544
* 1433 69
= 15546 1
* 127 83
* 127 69
* 142 15549
= 15550 1
* 127 13330
* 161 163
= 1 15553
spec 5307 70 5313
refl 759
law 15556
subst 15554 759 15552 15555 15557
= 15550 1339
= 15549 1
* 17 163
= 1 15561
= 15561 1
= 15561 70
refl 13330
law 15565
subst 15564 70 2224 4902 15566
subst 15563 14783 14650 14804 15567
subst 15562 13330 14650 15568 15566
* 17 64
= 15156 1
* 1 69
= 15165 59
refl 15572
law 15574
subst 15573 69 2334 4652 15575
* 2224 5
spec 5423 5 5424
* 70 5
= 15173 2224
refl 15579
law 15581
subst 15580 70 2224 4902 15582
= 1 15173
spec 5291 5 5434
subst 15584 15579 15570 15585 15582
subst 15571 15579 15577 15583 15586
subst 15571 15577 15572 15578 15587
subst 15571 15572 14650 15576 15588
= 15549 701
refl 83
law 15591
subst 15590 59 64 14393 15592
subst 15560 15570 14650 15589 15593
subst 15560 14650 13330 15569 15594
refl 15548
law 15596
subst 15559 83 13330 15595 15597
subst 15551 15552 759 15558 15598
spec 13720 59 13721
subst 15547 15548 759 15599 15600
gen 15601
gen 15602
gen 15603
gen 15604
mp 764 15545 15605
intro 15606
* 17 14299
s 15608
= 6566 15609
imp 15610 89
all 15611
imp 15612 89
s 59
* 6 15614
= 15615 750
spec 15611 15614 1984
s 64
* 208 15618
* 1 1
* 1 15620
s 15621
= 15619 15622
* 6 5
s 15624
* 404 15625
= 15626 1
+ 15620 15621
+ 15620 15628
+ 15620 15629
+ 1 15630
+ 1 15631
+ 1 15632
+ 51 15633
+ 51 15634
* 208 208
* 208 15636
s 15637
* 6 6
* 6 15639
s 15640
= 1 15641
= 15641 1
+ 15634 51
+ 748 749
+ 748 15645
+ 748 15646
+ 5 15647
+ 5 15648
+ 5 15649
+ 51 15650
+ 15651 51
= 15652 1
+ 15633 51
+ 51 15654
+ 15650 51
+ 51 15656
= 15657 371
= 15656 1
+ 51 15632
+ 1 15660
spec 3720 15632 3722
+ 15632 51
+ 1 15663
+ 15649 51
+ 5 15665
= 15666 8
= 15665 1
+ 51 15631
+ 1 15669
spec 3720 15631 3722
+ 15631 51
+ 1 15672
+ 15648 51
+ 5 15674
= 15675 8
= 15674 1
+ 51 15630
+ 1 15678
spec 3720 15630 3722
+ 15630 51
+ 1 15681
+ 15647 51
+ 5 15683
= 15684 8
= 15683 1
+ 51 15629
+ 15620 15687
+ 748 371
+ 748 1
+ 51 15690
= 15689 15691
+ 14299 8
+ 14299 1
+ 5 15694
= 15693 15695
all 15696
spec 34 15620 1984
spec 15697 51 15698
spec 15692 15629 15699
+ 15629 51
+ 15620 15701
+ 15646 51
+ 748 15703
= 15704 15690
= 15703 1
+ 51 15628
+ 15620 15707
spec 15692 15628 15699
+ 15628 51
+ 15620 15710
+ 15645 51
+ 748 15712
= 15713 15690
= 15712 1
+ 51 15621
+ 15620 15716
spec 15692 15621 15699
+ 15621 51
+ 15620 15719
+ 749 51
+ 748 15721
= 15722 15690
+ 749 1
+ 1 749
= 15724 15725
spec 15 15621 1984
spec 15726 51 15727
refl 15720
law 15729
subst 15723 15719 15716 15728 15730
+ 15645 1
+ 748 15724
= 15732 15733
+ 14299 5
+ 15735 1
= 15736 15693
all 15737
spec 23 15620 1984
spec 15738 15621 15739
spec 15734 51 15740
subst 15715 15720 15717 15731 15741
subst 15715 15717 15707 15718 15742
refl 15711
law 15744
subst 15714 15710 15707 15743 15745
+ 15646 1
+ 748 15732
= 15747 15748
spec 15738 15628 15739
spec 15749 51 15750
subst 15706 15711 15708 15746 15751
subst 15706 15708 15687 15709 15752
refl 15702
law 15754
subst 15705 15701 15687 15753 15755
+ 15647 1
+ 748 15747
= 15757 15758
spec 15738 15629 15739
spec 15759 51 15760
subst 15686 15702 15688 15756 15761
subst 15686 15688 15678 15700 15762
refl 15682
law 15764
subst 15685 15681 15678 15763 15765
+ 15648 1
+ 5 15757
= 15767 15768
spec 22 15630 3733
spec 15769 51 15770
subst 15677 15682 15679 15766 15771
subst 15677 15679 15669 15680 15772
refl 15673
law 15774
subst 15676 15672 15669 15773 15775
+ 15649 1
+ 5 15767
= 15777 15778
spec 22 15631 3733
spec 15779 51 15780
subst 15668 15673 15670 15776 15781
subst 15668 15670 15660 15671 15782
refl 15664
law 15784
subst 15667 15663 15660 15783 15785
+ 15650 1
+ 5 15777
= 15787 15788
spec 22 15632 3733
spec 15789 51 15790
subst 15659 15664 15661 15786 15791
subst 15659 15661 15634 15662 15792
refl 15655
law 15794
subst 15658 15654 15634 15793 15795
+ 15651 1
+ 51 15787
= 15797 15798
spec 14348 15633 14349
spec 15799 51 15800
subst 15653 15655 15635 15796 15801
s 15634
= 1 15652
+ 15634 0
s 15805
+ 15651 0
s 15807
= 15808 208
add0 15634
law 15810
refl 15806
law 15812
subst 15809 15805 15634 15811 15813
addS 15634 0
law 15815
subst 15653 15806 15803 15814 15816
refl 15644
law 15818
subst 15804 15644 15803 15817 15819
= 15641 208
= 15640 1
+ 1 15620
+ 1 15823
+ 51 15824
* 371 15825
+ 5 748
+ 5 15827
+ 51 15828
* 2235 15829
= 15830 1
+ 1 15629
+ 15825 15832
+ 5 15646
+ 15829 15834
= 15835 1
+ 15824 15832
+ 51 15837
+ 15828 15834
+ 51 15839
= 15840 371
= 15839 1
+ 15823 15832
+ 1 15843
+ 15827 15834
+ 5 15845
= 15846 8
= 15845 1
+ 15620 15832
+ 1 15849
+ 748 15834
+ 5 15851
= 15852 8
+ 748 8
+ 5 15690
= 15854 15855
spec 15697 1 15698
spec 15856 15629 15857
refl 15850
law 15859
subst 15853 15849 15631 15858 15860
+ 15827 1
= 15862 15855
spec 22 15620 3733
spec 15863 15832 15864
subst 15848 15850 15632 15861 15865
refl 15844
law 15867
subst 15847 15843 15632 15866 15868
+ 15828 1
+ 5 15862
= 15870 15871
spec 22 15823 3733
spec 15872 15832 15873
subst 15842 15844 15633 15869 15874
refl 15838
law 15876
subst 15841 15837 15633 15875 15877
+ 15829 1
+ 51 15870
= 15879 15880
spec 14348 15824 14349
spec 15881 15832 15882
subst 15836 15838 15634 15878 15883
* 51 15825
* 1 15825
+ 15885 15886
* 51 15829
* 5 15829
+ 15888 15889
= 15890 1
+ 15825 15886
+ 15829 15889
= 15893 15879
= 15889 1
* 1 15824
+ 52 15896
* 5 15828
+ 12439 15898
= 15899 1
+ 1 15896
+ 5 15898
= 15902 8
= 15898 1
* 1 15823
+ 15620 15905
* 5 15827
+ 748 15907
= 15908 15690
* 5 8
+ 748 59
= 15910 15911
spec 73 1 12492
spec 15912 15620 15913
refl 15906
law 15915
subst 15909 15905 15628 15914 15916
spec 15912 15823 15913
subst 15904 15906 15629 15917 15918
refl 15901
law 15920
subst 15903 15896 15629 15919 15921
+ 1 15898
= 15899 15923
refl 15897
law 15925
subst 15924 52 1 12500 15926
subst 15900 15901 15832 15922 15927
spec 12507 15824 12508
subst 15895 15897 15832 15928 15929
refl 15892
law 15931
subst 15894 15886 15832 15930 15932
+ 1 15889
= 15890 15934
= 15888 1
* 51 15824
+ 14456 15937
* 51 15828
+ 14456 15939
= 15940 1
+ 51 15937
+ 51 15939
= 15943 371
= 15939 1
* 51 15823
+ 55 15946
* 51 15827
+ 372 15948
= 15949 1
+ 1 15946
+ 5 15948
= 15952 8
= 15948 1
* 51 15620
+ 55 15955
* 51 748
+ 372 15957
= 15958 1
+ 1 15955
+ 5 15957
= 15961 8
spec 56 15620 1984
refl 15960
law 15964
subst 15962 15955 15620 15963 15965
+ 1 15957
= 15958 15967
refl 15956
law 15969
subst 15968 55 1 12960 15970
subst 15959 15960 15823 15966 15971
spec 13808 1 13809
spec 13807 15620 15973
subst 15954 15956 15823 15972 15974
refl 15951
law 15976
subst 15953 15946 15823 15975 15977
+ 1 15948
= 15949 15979
refl 15947
law 15981
subst 15980 55 1 12960 15982
subst 15950 15951 15824 15978 15983
spec 13807 15823 15973
subst 15945 15947 15824 15984 15985
refl 15942
law 15987
subst 15944 15937 15824 15986 15988
+ 1 15939
= 15940 15990
refl 15938
law 15992
subst 15991 14456 51 14471 15993
subst 15941 15942 15825 15989 15994
spec 14478 15824 14479
subst 15936 15938 15825 15995 15996
refl 15887
law 15998
subst 15935 15885 15825 15997 15999
subst 15891 15892 15833 15933 16000
spec 2254 15825 2257
subst 15831 15887 15833 16001 16002
subst 15831 15833 15634 15884 16003
* 371 15636
* 2235 15639
= 16006 2252
= 15639 1
* 371 371
* 2235 2235
= 16010 1
+ 371 15823
spec 14347 15823 14906
* 1 371
+ 14476 16014
* 51 2235
* 5 2235
+ 16016 16017
= 16018 1
+ 371 16014
+ 2235 16017
= 16021 14346
= 16017 1
+ 52 15620
+ 12439 748
+ 1 748
= 16025 16026
refl 16024
law 16028
subst 16027 52 1 12500 16029
spec 12507 1 12508
subst 16023 16024 15823 16030 16031
refl 16020
law 16033
subst 16022 16014 15823 16032 16034
+ 1 16017
= 16018 16036
= 16016 1
+ 14456 372
= 16039 1
+ 51 55
+ 51 372
= 16042 371
refl 16041
law 16044
subst 16043 55 1 12960 16045
+ 1 372
= 16039 16047
refl 14477
law 16049
subst 16048 14456 51 14471 16050
subst 16040 16041 371 16046 16051
spec 14478 1 14479
subst 16038 14477 371 16052 16053
refl 16015
law 16055
subst 16037 14476 371 16054 16056
subst 16019 16020 16012 16035 16057
spec 2254 371 2257
subst 16011 16015 16012 16058 16059
subst 16011 16012 15825 16013 16060
* 371 208
* 2235 6
= 16063 2252
refl 16062
law 16065
subst 16064 208 371 2286 16066
* 1 6
= 15639 16068
refl 15636
law 16070
subst 16069 208 371 2286 16071
subst 16008 16062 16009 16067 16072
subst 16008 16009 15825 16061 16073
refl 16005
law 16075
subst 16007 15636 15825 16074 16076
* 1 15639
= 15640 16078
refl 15637
law 16080
subst 16079 208 371 2286 16081
subst 15822 16005 15826 16077 16082
subst 15822 15826 15634 16004 16083
refl 15638
law 16085
subst 15821 15637 15634 16084 16086
subst 15643 15803 15644 15820 16087
subst 15643 15644 15635 15802 16088
subst 15642 15638 15635 16089 16086
+ 51 371
+ 51 15823
* 16091 16092
+ 51 2235
+ 51 15827
* 16094 16095
= 16096 1
+ 1 15832
+ 51 16098
+ 16092 16099
+ 5 15834
+ 51 16101
+ 16095 16102
= 16103 1
+ 15823 16099
+ 51 16105
+ 15827 16102
+ 51 16107
= 16108 371
= 16107 1
+ 15620 16099
+ 1 16111
+ 748 16102
+ 5 16113
= 16114 8
= 16113 1
+ 15620 16098
+ 51 16117
+ 748 16101
+ 51 16119
= 16120 371
= 16119 1
spec 15856 15832 15857
subst 16122 15850 15632 15861 16123
refl 16118
law 16125
subst 16121 16117 15632 16124 16126
spec 15692 16098 15699
subst 16116 16118 15660 16127 16128
refl 16112
law 16130
subst 16115 16111 15660 16129 16131
spec 15863 16099 15864
subst 16110 16112 15661 16132 16133
subst 16110 15661 15634 15662 16134
refl 16106
law 16136
subst 16109 16105 15634 16135 16137
+ 16095 1
+ 51 15862
= 16139 16140
spec 14348 15823 14349
spec 16141 16099 16142
subst 16104 16106 15635 16138 16143
* 51 16092
* 371 16092
+ 16145 16146
* 51 16095
* 2235 16095
+ 16148 16149
= 16150 1
+ 16092 16146
+ 16095 16149
= 16153 16139
= 16149 1
+ 1 15628
+ 16092 16156
+ 5 15645
+ 16095 16158
= 16159 1
+ 15823 16156
+ 51 16161
+ 15827 16158
+ 51 16163
= 16164 371
= 16163 1
+ 15620 16156
+ 1 16167
+ 748 16158
+ 5 16169
= 16170 8
spec 15856 15628 15857
refl 16168
law 16173
subst 16171 16167 15832 16172 16174
spec 15863 16156 15864
subst 16166 16168 16098 16175 16176
refl 16162
law 16178
subst 16165 16161 16098 16177 16179
spec 16141 16156 16142
subst 16160 16162 16099 16180 16181
* 1 16092
+ 16145 16183
* 5 16095
+ 16148 16185
= 16186 1
+ 16092 16183
+ 16095 16185
= 16189 16139
= 16185 1
+ 52 15905
+ 12439 15907
= 16193 1
+ 1 15905
+ 5 15907
= 16196 8
refl 16195
law 16198
subst 16197 15905 15628 15914 16199
+ 1 15907
= 16193 16201
refl 16192
law 16203
subst 16202 52 1 12500 16204
subst 16194 16195 16156 16200 16205
spec 12507 15823 12508
subst 16191 16192 16156 16206 16207
refl 16188
law 16209
subst 16190 16183 16156 16208 16210
+ 1 16185
= 16186 16212
= 16148 1
+ 14456 15946
+ 14456 15948
= 16216 1
+ 51 15946
+ 51 15948
= 16219 371
refl 16218
law 16221
subst 16220 15946 15823 15975 16222
= 16216 15979
refl 16215
law 16225
subst 16224 14456 51 14471 16226
subst 16217 16218 16092 16223 16227
spec 14478 15823 14479
subst 16214 16215 16092 16228 16229
refl 16184
law 16231
subst 16213 16145 16092 16230 16232
subst 16187 16188 16157 16211 16233
spec 2254 16092 2257
subst 16155 16184 16157 16234 16235
subst 16155 16157 16099 16182 16236
refl 16152
law 16238
subst 16154 16146 16099 16237 16239
+ 1 16149
= 16150 16241
refl 16147
law 16243
subst 16242 16145 16092 16230 16244
subst 16151 16152 16100 16240 16245
* 16094 1
+ 55 2252
= 16247 16248
spec 2255 371 2256
spec 16249 16092 16250
subst 16097 16147 16100 16246 16251
subst 16097 16100 15635 16144 16252
* 208 1
s 16254
* 16091 16255
* 16094 15625
= 16257 16247
= 15625 1
+ 15823 51
+ 15827 51
= 16261 1
+ 51 15620
+ 1 16263
spec 3720 15620 3722
+ 15620 51
+ 1 16266
+ 748 51
+ 5 16268
= 16269 8
= 15690 16026
spec 15 15620 1984
spec 16271 51 16272
refl 16267
law 16274
subst 16270 16266 16263 16273 16275
spec 15863 51 15864
subst 16262 16267 16264 16276 16277
subst 16262 16264 16092 16265 16278
s 15823
= 1 16261
+ 15823 0
s 16282
+ 15827 0
s 16284
= 16285 208
add0 15823
law 16287
refl 16283
law 16289
subst 16286 16282 15823 16288 16290
addS 15823 0
law 16292
subst 16262 16283 16280 16291 16293
refl 16260
law 16295
subst 16281 16260 16280 16294 16296
= 15625 208
= 15624 1
* 371 1
* 2235 5
= 16301 1
+ 55 15620
+ 372 748
= 16304 16026
refl 16303
law 16306
subst 16305 55 1 12960 16307
spec 2254 1 2257
subst 16302 16303 15823 16308 16309
= 15624 64
refl 16254
law 16312
subst 16311 208 371 2286 16313
subst 16299 16300 15823 16310 16314
refl 16255
law 16316
subst 16298 16254 15823 16315 16317
subst 16259 16280 16260 16297 16318
subst 16259 16260 16092 16279 16319
refl 16256
law 16321
subst 16258 16255 16092 16320 16322
* 1 15625
= 15626 16324
s 208
= 404 1
+ 371 51
+ 2235 51
= 16329 1
+ 51 2264
+ 51 2267
= 16332 371
refl 16331
law 16334
subst 16333 2264 371 2266 16335
spec 14347 51 14906
subst 16330 16331 16091 16336 16337
s 371
= 1 16329
+ 371 0
s 16341
+ 2235 0
s 16343
= 16344 208
add0 371
law 16346
refl 16342
law 16348
subst 16345 16341 371 16347 16349
addS 371 0
law 16351
subst 16330 16342 16339 16350 16352
refl 16328
law 16354
subst 16340 16328 16339 16353 16355
= 404 208
refl 16326
law 16358
subst 16357 208 371 2286 16359
subst 16327 16339 16328 16356 16360
subst 16327 16328 16091 16338 16361
* 16326 16255
refl 16363
law 16364
subst 16325 16326 16091 16362 16365
subst 15627 16256 16093 16323 16366
subst 15627 16093 15635 16253 16367
subst 15627 15635 15638 16090 16368
subst 15623 208 5 8705 16369
mp 15616 15617 16370
intro 16371
mp 15613 1984 16372
intro 16373
gen 16374
mp 211 8698 16375
intro 16376
dne 16377
intro 16378
gen 16379
mp 756 15607 16380
intro 16381
spec 213 1 1984
mp 207 16383 6839
intro 16384
gen 16385
mp 747 16382 16386
intro 16387
= 8 276
imp 16389 89
all 16390
imp 16391 89
imp 16392 731
imp 692 16393
all 16394
imp 16395 735
imp 16396 89
imp 16397 89
imp 692 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 743 16403
all 16404
imp 1189 731
imp 692 16406
all 16407
imp 16408 215
imp 16409 89
imp 16410 89
imp 692 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
ind 743
= 59 183
imp 16418 89
all 16419
imp 16420 89
imp 1189 16421
imp 692 16422
all 16423
imp 117 89
imp 16424 16425
imp 16426 89
imp 16427 89
imp 475 16428
imp 16429 89
spec 16414 208 1984
mp 475 1984 14855
= 371 0
imp 16433 89
all 16434
imp 16435 89
spec 196 0 1984
spec 6492 1 6493
spec 6491 0 16438
mp 692 16439 1984
mp 1189 16440 1984
mp 16436 16437 16441
intro 16442
dne 16443
intro 16444
intro 16445
gen 16446
mp 16424 1984 16447
mp 117 16448 11755
intro 16449
mp 16427 16432 16450
intro 16451
mp 16430 16431 16452
intro 16453
mp 16416 16417 16454
= 8 253
imp 16456 89
all 16457
imp 16458 89
imp 16459 731
imp 692 16460
all 16461
imp 936 89
imp 16462 16463
imp 16464 89
imp 16465 89
imp 692 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
* 5 183
= 371 16472
imp 16473 89
all 16474
imp 16475 89
* 17 276
= 59 16477
imp 16478 89
all 16479
imp 16480 89
imp 16392 16481
imp 692 16482
all 16483
= 128 16472
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
imp 16484 16489
imp 16490 89
imp 16491 89
imp 16476 16492
imp 16493 89
spec 16469 16068 1984
spec 699 1 1984
spec 698 6 16496
mp 692 16497 1984
spec 475 5 1984
mp 6859 16498 16499
mp 16476 1984 16500
= 1 183
imp 16502 89
spec 4804 183 4806
imp 772 399
imp 692 16505
spec 16506 1 1984
mp 692 16507 1984
spec 714 17 5595
spec 224 183 14180
mp 16392 16510 1984
mp 16503 16511 1984
mp 293 16509 16512
mp 727 16508 16513
mp 731 16504 16514
mp 16481 1984 16515
intro 16516
= 64 16472
spec 16479 5 1984
= 2224 16477
subst 1153 1 183 1984 6836
* 1 276
= 281 16522
spec 66 183 1984
spec 16523 5 16524
subst 16520 183 1 16521 16525
mp 16518 16519 16526
intro 16527
mp 16481 1984 16528
intro 16529
mp 16503 16517 16530
intro 16531
dne 16532
intro 16533
intro 16534
gen 16535
mp 16484 1984 16536
= 8 16472
imp 16538 89
all 16539
imp 16540 89
spec 10911 1 10912
spec 11917 16068 16542
mp 136 16543 1984
spec 722 1 1984
spec 721 6 16545
mp 6859 16546 16499
mp 16541 16544 16547
mp 16488 16537 16548
intro 16549
mp 16491 16501 16550
intro 16551
mp 16494 16495 16552
intro 16553
intro 16554
mp 136 1984 1984
intro 16556
intro 16557
mp 736 1984 16558
intro 16559
dne 16560
mp 136 16555 16561
intro 16562
mp 734 1984 1984
intro 16564
intro 16565
mp 736 1984 16566
intro 16567
dne 16568
mp 734 16563 16569
intro 16570
mp 737 1984 1984
intro 16572
intro 16573
mp 739 1984 16574
intro 16575
dne 16576
mp 737 16571 16577
intro 16578
mp 739 1984 11079
intro 16580
dne 16581
mp 692 16579 16582
intro 16583
mp 740 16584 1984
mp 16471 1984 16585
intro 16586
gen 16587
mp 742 1984 16588
intro 16589
dne 16590
intro 16591
gen 16592
mp 16405 16455 16593
gen 16594
mp 745 16388 16595
intro 16596
+ 4819 1
= 16598 69
imp 16599 89
all 16600
imp 16601 89
= 25 4819
imp 16603 89
all 16604
imp 16605 89
= 128 13227
imp 16607 89
all 16608
imp 16609 89
+ 13227 1
= 16611 5
imp 16612 89
all 16613
imp 16614 89
imp 16615 136
imp 16610 16616
spec 11918 12439 11919
spec 16617 59 16618
= 5 12439
imp 1449 136
spec 125 5 1984
spec 16621 12439 16622
= 1 4819
refl 12439
law 16625
subst 16624 12439 5 12464 16626
mp 16620 16623 16627
mp 16606 16619 16628
= 16611 163
imp 16630 89
all 16631
imp 16632 89
imp 692 16633
imp 5479 16634
= 162 1337
imp 16636 89
all 16637
imp 16638 89
imp 123 16639
imp 11966 16640
all 16641
= 6074 163
imp 16643 89
all 16644
imp 16645 89
imp 123 16646
imp 6534 16647
all 16648
all 16649
spec 172 5 1984
spec 16650 5 16651
spec 16642 51 16652
spec 16635 1 16653
mp 5475 16654 5501
mp 692 16655 1984
mp 16602 16629 16656
intro 16657
gen 16658
gen 16659
mp 723 16597 16660
intro 16661
+ 3394 1
= 16663 2267
imp 16664 89
all 16665
imp 16666 89
= 3446 18
imp 16668 89
all 16669
imp 16670 89
imp 16671 11915
all 16672
spec 181 5 1984
spec 16673 1 16674
spec 179 51 16675
= 184 2267
imp 16677 89
all 16678
imp 16679 89
= 16663 183
imp 16681 89
all 16682
imp 16683 89
+ 3396 1
= 16685 276
imp 16686 89
all 16687
imp 16688 89
= 16685 5
imp 16690 89
all 16691
imp 16692 89
imp 5610 16693
imp 16689 16694
+ 3433 1
= 16696 17
imp 16697 89
all 16698
imp 16699 89
= 16696 5
imp 16701 89
all 16702
imp 16703 89
imp 123 16704
imp 16700 16705
all 16706
spec 140 2267 1984
spec 16707 6 16708
spec 16695 2264 16709
= 2267 6
imp 14888 16693
spec 125 2267 1984
spec 16712 6 16713
refl 6
law 16715
subst 16502 6 2235 14899 16716
subst 14888 2235 6 16717 14886
mp 16711 16714 16718
mp 16684 16710 16719
= 7 2267
imp 16721 89
all 16722
imp 16723 89
imp 201 5610
imp 6551 16725
spec 11164 208 11165
spec 16726 2264 16727
mp 188 16728 1984
= 208 2264
imp 2263 201
spec 125 208 1984
spec 16731 2264 16732
subst 2268 2264 371 2266 2284
subst 2263 371 2264 16734 2286
mp 16730 16733 16735
mp 16724 16729 16736
mp 16680 16720 16737
mp 16667 16676 16738
intro 16739
gen 16740
gen 16741
mp 716 16662 16742
intro 16743
= 1339 757
imp 16745 89
all 16746
imp 16747 89
* 127 64
= 16749 69
spec 16746 64 1984
* 142 2334
= 16752 1
* 701 5
* 1337 17
= 16755 2224
refl 16754
law 16757
subst 16756 701 17 1984 16758
= 1 16755
spec 5406 5 5407
subst 16760 16754 16749 16761 16758
subst 16753 16754 69 16759 16762
mp 16750 16751 16763
intro 16764
mp 16748 1984 16765
intro 16766
gen 16767
mp 704 1984 16768
intro 16769
dne 16770
intro 16771
gen 16772
gen 16773
gen 16774
mp 713 16744 16775
intro 16776
+ 14456 1
= 16778 69
imp 16779 89
all 16780
imp 16781 89
= 371 14456
imp 16783 89
all 16784
imp 16785 89
= 16778 5
imp 16787 89
all 16788
imp 16789 89
imp 16790 692
imp 16786 16791
spec 6492 14456 6493
spec 16792 59 16793
= 51 14456
= 51 1
imp 16796 692
spec 125 51 1984
spec 16797 14456 16798
= 1 14456
refl 14456
law 16801
subst 16800 14456 51 14471 16802
mp 16795 16799 16803
mp 16786 16794 16804
= 16778 163
imp 16806 89
all 16807
imp 16808 89
imp 692 16809
imp 874 16810
= 11977 1337
imp 16812 89
all 16813
imp 16814 89
imp 123 16815
imp 768 16816
all 16817
spec 11992 5 11993
spec 16818 51 16819
spec 16811 1 16820
mp 688 16821 1984
mp 692 16822 1984
mp 16782 16805 16823
intro 16824
intro 16825
gen 16826
gen 16827
mp 700 16777 16828
intro 16829
= 0 379
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 377 16835
imp 16836 89
= 0 414
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
imp 412 16842
imp 16843 89
imp 4707 16844
imp 4707 89
= 0 428
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 427 16851
imp 16852 89
imp 16846 16853
imp 16854 89
imp 16845 16855
imp 16856 89
imp 11141 16857
imp 390 16858
all 16859
all 16860
imp 16837 89
imp 16861 16862
imp 16863 89
imp 16864 89
imp 16837 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
spec 681 0 1984
* 51 0
s 16872
= 371 16873
imp 16874 89
all 16875
imp 16876 89
* 1 16873
+ 16878 0
= 0 16879
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
imp 16877 16884
imp 16885 89
* 183 0
s 16887
= 7 16888
imp 16889 89
all 16890
imp 16891 89
* 1 16888
+ 16893 5
= 0 16894
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 16892 16899
imp 16900 89
* 406 0
s 16902
= 405 16903
imp 16904 89
all 16905
imp 16906 89
* 1 16903
+ 16908 6
= 0 16909
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 16907 16914
imp 16915 89
imp 1072 16916
= 7 16903
imp 16918 89
all 16919
imp 16920 89
+ 16908 5
= 0 16922
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
imp 16921 16927
imp 16928 89
imp 1073 16929
imp 16930 89
imp 16917 16931
imp 16932 89
imp 16901 16933
imp 390 16934
all 16935
all 16936
imp 16886 89
imp 16937 16938
imp 16939 89
imp 16940 89
imp 16886 16941
imp 16942 89
spec 16868 0 1984
+ 51 0
= 16945 16873
spec 16875 0 1984
= 16945 1
= 1 16873
= 16873 208
mul0 51
law 16951
refl 16873
law 16953
subst 16950 16872 0 16952 16954
subst 16949 16873 51 16955 16954
add0 51
law 16957
subst 16948 51 16873 16956 16958
mp 16946 16947 16959
intro 16960
mp 16877 1984 16961
* 0 16873
+ 16963 0
= 0 16964
spec 16881 0 1984
= 1 16964
= 16964 1
+ 0 0
add0 0
law 16970
= 16964 2270
= 16963 1
* 0 51
spec 49 51 1984
= 16963 48
refl 16963
law 16977
subst 16976 16873 51 16955 16978
subst 16973 16974 0 16975 16979
refl 16964
law 16981
subst 16972 16963 0 16980 16982
subst 16968 16969 0 16971 16983
subst 16967 16964 0 16984 16982
mp 16965 16966 16985
intro 16986
mp 16883 16962 16987
intro 16988
mp 16886 1984 16989
mp 16937 1984 11177
mp 16886 16991 16989
intro 16992
mp 16940 16990 16993
intro 16994
mp 16943 16944 16995
intro 16996
mp 16870 16871 16997
intro 16998
gen 16999
mp 684 16830 17000
intro 17001
imp 1150 119
imp 4180 17003
all 17004
all 17005
imp 653 17006
all 17007
imp 2173 2812
imp 17009 89
imp 17010 89
imp 386 17011
imp 17012 89
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 2184 119
imp 17019 17020
all 17021
all 17022
ind 653
imp 2793 206
spec 470 17 1984
spec 17025 1 17026
mp 2184 17027 1984
subst 1153 1 0 17028 6836
spec 17025 5 17026
mp 17019 17030 1984
subst 1449 0 1 17029 17031
intro 17032
intro 17033
gen 17034
gen 17035
mp 17023 17024 17036
= 17 208
imp 4210 17038
imp 4212 1449
imp 17040 89
imp 17039 17041
imp 17042 89
imp 17043 89
imp 4572 17044
imp 17045 89
imp 17046 89
all 17047
= 444 3184
imp 17049 89
all 17050
imp 17051 89
+ 3189 127
= 17 17053
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
imp 17052 17058
imp 17059 89
imp 17060 89
imp 4221 17061
imp 17062 89
imp 17063 89
imp 386 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
all 17070
imp 17071 89
imp 4248 209
imp 4250 119
imp 17074 89
imp 17073 17075
imp 17076 89
imp 17077 89
imp 17072 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 4208 17083
imp 4287 209
imp 4289 119
imp 17086 89
imp 17085 17087
imp 17088 89
imp 17089 89
imp 8973 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 9035 17095
all 17096
spec 624 127 1984
spec 17097 17 17098
spec 17084 5 17099
mp 4180 17100 1984
imp 4248 17038
imp 4250 1449
imp 17103 89
imp 17102 17104
imp 17105 89
imp 17106 89
imp 17072 17107
imp 17108 89
imp 17109 89
all 17110
imp 9580 3179
all 17112
all 17113
* 3018 5
s 17115
= 444 17116
imp 17117 89
all 17118
imp 17119 89
* 1 17116
+ 17121 127
= 17 17122
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
imp 17120 17127
imp 17128 89
imp 17129 89
imp 17114 17130
imp 17131 89
imp 17132 89
imp 386 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 9319 209
imp 9321 119
imp 17143 89
imp 17142 17144
imp 17145 89
imp 17146 89
imp 17141 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 4246 17152
imp 3274 587
imp 17154 89
imp 17155 89
imp 386 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 3301 209
imp 3303 119
imp 17166 89
imp 17165 17167
imp 17168 89
imp 17169 89
imp 17164 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
imp 3598 17175
all 17176
spec 624 142 1984
spec 17177 127 17178
spec 17153 5 17179
mp 8933 17180 1984
= 127 17
mp 17103 1984 1984
intro 17183
intro 17184
mp 17105 1984 17185
intro 17186
dne 17187
mp 4250 17188 1984
subst 1217 17 1 17189 6873
= 6573 17116
imp 17191 89
all 17192
imp 17193 89
+ 17121 255
= 17 17195
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 17194 17200
imp 17201 89
imp 17202 89
imp 17114 17203
imp 17204 89
imp 17205 89
imp 386 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17141 1449
imp 17214 17215
= 184 1951
imp 17217 89
all 17218
imp 17219 89
imp 17220 3271
all 17221
all 17222
* 3210 5
s 17224
= 254 17225
imp 17226 89
all 17227
imp 17228 89
* 1 17225
+ 17230 142
= 17 17231
imp 17232 89
all 17233
imp 17234 89
imp 17235 89
imp 17229 17236
imp 17237 89
imp 17238 89
imp 17223 17239
imp 17240 89
imp 17241 89
imp 386 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
= 444 17225
imp 17251 89
all 17252
imp 17253 89
+ 17230 127
= 17 17255
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 17254 17260
imp 17261 89
imp 17262 89
imp 17223 17263
imp 17264 89
imp 17265 89
imp 386 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 17274 119
imp 17250 17275
all 17276
spec 17277 5 1984
spec 17216 1 17278
mp 4232 17279 1984
mp 17072 17280 1984
subst 1449 1 17 17190 17281
= 127 6
imp 4248 17283
imp 4250 1448
imp 17285 89
imp 17284 17286
mp 17285 1984 1984
intro 17288
intro 17289
mp 17287 1984 17290
intro 17291
dne 17292
mp 4250 17293 1984
subst 8332 5 17 17282 17294
mp 17182 1984 17295
intro 17296
mp 17102 1984 1984
intro 17298
intro 17299
mp 17105 1984 17300
intro 17301
dne 17302
mp 4248 17303 1984
subst 1217 17 208 17304 6873
= 183 208
subst 17306 5 1 17281 16716
subst 14885 208 17 17305 17307
mp 17284 1984 1984
intro 17309
intro 17310
mp 17287 1984 17311
intro 17312
dne 17313
mp 4248 17314 1984
subst 8332 6 17 17308 17315
mp 17182 1984 17316
intro 17317
mp 4250 17297 17318
intro 17319
dne 17320
intro 17321
mp 17106 1984 1984
intro 17323
intro 17324
mp 17108 1984 17325
intro 17326
dne 17327
mp 17106 17322 17328
intro 17329
mp 17072 1984 1984
intro 17331
intro 17332
mp 17108 1984 17333
intro 17334
dne 17335
mp 17072 17330 17336
intro 17337
mp 17109 17338 1984
mp 17182 1984 17339
intro 17340
gen 17341
mp 17111 17181 17342
intro 17343
dne 17344
intro 17345
mp 17043 1984 1984
intro 17347
intro 17348
mp 17045 1984 17349
intro 17350
dne 17351
mp 17043 17346 17352
intro 17353
mp 4572 1984 1984
intro 17355
intro 17356
mp 17045 1984 17357
intro 17358
dne 17359
mp 4572 17354 17360
intro 17361
mp 17046 17362 1984
mp 37 1984 17363
intro 17364
gen 17365
mp 17048 17101 17366
intro 17367
dne 17368
intro 17369
intro 17370
gen 17371
gen 17372
intro 17373
gen 17374
mp 17008 17037 17375
gen 17376
mp 655 17002 17377
intro 17378
imp 17048 89
= 127 208
imp 4248 17381
imp 4250 6270
imp 17383 89
imp 17382 17384
imp 17385 89
imp 17386 89
imp 17072 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
s 15478
= 7 17393
imp 17394 89
all 17395
imp 17396 89
* 1 17393
+ 17398 5
= 127 17399
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
imp 17397 17404
imp 17405 89
imp 17406 89
all 17407
imp 9351 89
all 17409
imp 17410 89
all 17411
spec 498 5 1984
spec 17412 1 17413
spec 496 127 17414
imp 9319 5247
imp 9321 8332
imp 17417 89
imp 17416 17418
imp 17419 89
imp 17420 89
imp 17141 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
spec 17424 1 1984
= 142 379
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
imp 377 17432
imp 17433 89
= 500 315
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
imp 313 17439
imp 17440 89
= 500 414
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 412 17446
imp 17447 89
imp 2430 17448
= 500 428
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 427 17454
imp 17455 89
imp 2432 17456
imp 17457 89
imp 17449 17458
imp 17459 89
imp 17441 17460
imp 2508 17461
all 17462
all 17463
= 184 2513
imp 17465 89
all 17466
imp 17467 89
+ 2518 17
= 142 17469
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
imp 17468 17474
imp 17475 89
imp 17476 89
imp 17464 17477
imp 17478 89
imp 17479 89
imp 17434 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
spec 17070 17 1984
= 371 9430
imp 17487 89
all 17488
imp 17489 89
+ 9435 0
= 127 17491
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
imp 17490 17496
imp 17497 89
* 406 142
s 17499
= 405 17500
imp 17501 89
all 17502
imp 17503 89
* 1 17500
+ 17505 6
= 255 17506
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
imp 17504 17511
imp 17512 89
imp 561 17513
= 7 17500
imp 17515 89
all 17516
imp 17517 89
+ 17505 5
= 255 17519
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
imp 17518 17524
imp 17525 89
imp 563 17526
imp 17527 89
imp 17514 17528
imp 17529 89
imp 1045 17530
imp 554 17531
all 17532
all 17533
imp 17534 17407
imp 17535 89
imp 17536 89
imp 17498 17537
imp 17538 89
spec 17483 5 1984
mp 17498 1984 1984
= 444 3018
imp 17542 89
all 17543
imp 17544 89
imp 2428 607
all 17546
* 1079 255
s 17548
= 405 17549
imp 17550 89
all 17551
imp 17552 89
* 1 17549
+ 17554 6
= 500 17555
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
imp 17553 17560
imp 17561 89
imp 17547 17562
imp 17547 89
= 7 17549
imp 17565 89
all 17566
imp 17567 89
+ 17554 5
= 500 17569
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
imp 17568 17574
imp 17575 89
imp 17564 17576
imp 17577 89
imp 17563 17578
imp 17579 89
imp 10449 17580
imp 17545 17581
* 406 500
s 17583
= 405 17584
imp 17585 89
all 17586
imp 17587 89
* 1 17584
+ 17589 6
= 391 17590
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 17588 17595
imp 17596 89
imp 2544 17597
= 7 17584
imp 17599 89
all 17600
imp 17601 89
+ 17589 5
= 391 17603
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 17602 17608
imp 17609 89
imp 2546 17610
imp 17611 89
imp 17598 17612
imp 17613 89
imp 903 17614
imp 3214 17615
all 17616
spec 17617 5 1984
spec 17582 1 17618
= 7951 1115
imp 17620 89
all 17621
imp 17622 89
imp 10687 5610
imp 6325 17624
spec 11164 500 11165
spec 17625 501 17626
mp 554 17627 1984
spec 117 500 1984
mp 17623 17628 17629
mp 1119 17619 17630
mp 1045 17631 1984
intro 17632
intro 17633
gen 17634
gen 17635
mp 17534 1984 17636
mp 17406 17637 1984
intro 17638
mp 17536 17541 17639
intro 17640
mp 17539 17540 17641
intro 17642
mp 17485 17486 17643
intro 17644
mp 17072 1984 17645
* 1123 17
s 17647
= 405 17648
imp 17649 89
all 17650
imp 17651 89
* 1 17648
+ 17653 6
= 127 17654
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 17652 17659
imp 17660 89
= 254 17648
imp 17662 89
all 17663
imp 17664 89
+ 17653 142
= 127 17666
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17665 17671
imp 17672 89
* 3123 127
s 17674
= 6573 17675
imp 17676 89
all 17677
imp 17678 89
* 1 17675
+ 17680 255
= 142 17681
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
imp 17679 17686
imp 17687 89
= 7 17675
imp 17689 89
all 17690
imp 17691 89
+ 17680 5
= 142 17693
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
imp 17692 17698
imp 17699 89
imp 17700 8332
imp 17688 17701
* 3218 142
s 17703
= 184 17704
imp 17705 89
all 17706
imp 17707 89
* 1 17704
+ 17709 17
= 255 17710
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 17708 17715
imp 17716 89
= 7 17704
imp 17718 89
all 17719
imp 17720 89
+ 17709 5
= 255 17722
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
imp 17721 17727
imp 17728 89
imp 17729 119
imp 17717 17730
all 17731
imp 10449 119
imp 10437 17733
all 17734
all 17735
= 391 344
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
imp 342 17741
imp 17742 89
= 391 356
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
imp 355 17748
imp 17749 89
imp 17750 119
imp 17743 17751
all 17752
all 17753
all 17754
spec 369 17 1984
spec 17755 5 17756
spec 17736 253 17757
spec 17732 127 17758
spec 17702 208 17759
mp 17673 17760 1984
imp 4248 17661
= 7 17648
imp 17763 89
all 17764
imp 17765 89
+ 17653 5
= 127 17767
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
imp 17766 17772
imp 17773 89
imp 4250 17774
imp 17775 89
imp 17762 17776
= 6573 256
imp 17778 89
all 17779
imp 17780 89
= 6625 501
imp 17782 89
all 17783
imp 17784 89
* 501 127
s 17786
= 7 17787
imp 17788 89
all 17789
imp 17790 89
* 1 17787
+ 17792 5
= 142 17793
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 17791 17798
imp 17799 89
= 405 17675
imp 17801 89
all 17802
imp 17803 89
+ 17680 6
= 142 17805
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 17804 17810
imp 17811 89
imp 9319 17812
imp 9321 17700
imp 17814 89
imp 17813 17815
imp 17816 89
imp 17800 17817
imp 17785 17818
imp 1119 17531
all 17820
spec 17821 142 1984
spec 17819 1 17822
spec 107 253 1984
mp 17781 17823 17824
mp 17406 17825 1984
mp 17762 1984 1984
intro 17827
intro 17828
mp 17777 17826 17829
intro 17830
dne 17831
mp 4248 17832 1984
mp 17661 17761 17833
intro 17834
mp 17382 1984 17835
spec 17702 1 17759
mp 17673 17837 1984
mp 17775 1984 1984
intro 17839
intro 17840
mp 17777 17826 17841
intro 17842
dne 17843
mp 4250 17844 1984
mp 17774 17838 17845
intro 17846
mp 17383 17836 17847
intro 17848
mp 17386 17646 17849
intro 17850
mp 17389 17427 17851
intro 17852
mp 17426 1984 17853
intro 17854
gen 17855
mp 17408 17415 17856
intro 17857
dne 17858
intro 17859
mp 538 1984 1984
intro 17861
intro 17862
mp 540 1984 17863
intro 17864
dne 17865
mp 538 17860 17866
intro 17867
mp 522 1984 1984
intro 17869
intro 17870
mp 540 1984 17871
intro 17872
dne 17873
mp 522 17868 17874
intro 17875
mp 541 1984 1984
intro 17877
intro 17878
mp 543 1984 17879
intro 17880
dne 17881
mp 541 17876 17882
intro 17883
mp 543 1984 10183
intro 17885
dne 17886
mp 386 17884 17887
intro 17888
mp 544 17889 1984
mp 17392 1984 17890
intro 17891
gen 17892
mp 546 1984 17893
intro 17894
dne 17895
mp 17380 1984 17896
intro 17897
gen 17898
mp 549 1984 17899
intro 17900
dne 17901
intro 17902
gen 17903
gen 17904
gen 17905
mp 625 17379 17906
intro 17907
imp 331 89
all 17909
+ 851 5
= 17911 17
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
imp 355 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
spec 487 2333 1984
spec 17921 17 17922
imp 363 89
all 17924
imp 17925 89
spec 17924 1 1984
= 17911 255
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 355 17932
imp 17933 89
imp 17934 363
* 781 1
+ 17936 5
= 17937 500
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
imp 9195 17942
imp 17943 89
imp 17944 9204
all 17945
= 324 391
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 313 17951
imp 17952 89
= 391 315
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
imp 313 17958
imp 17959 89
imp 17953 17960
all 17961
all 17962
spec 492 127 1984
spec 17963 17 17964
spec 17946 5 17965
spec 17935 1 17966
mp 331 17967 1984
mp 322 17927 17968
intro 17969
mp 17926 1984 17970
intro 17971
gen 17972
mp 17910 17923 17973
intro 17974
dne 17975
gen 17976
gen 17977
gen 17978
mp 499 17908 17979
intro 17980
mp 313 1984 1984
intro 17982
intro 17983
mp 330 1984 17984
intro 17985
dne 17986
mp 313 1984 17987
mp 328 1984 1984
intro 17989
intro 17990
mp 330 1984 17991
intro 17992
dne 17993
spec 346 1 1984
+ 11860 17
= 17996 42
= 851 343
spec 66 309 1984
spec 17998 1 17999
refl 324
law 18001
subst 17997 323 314 18000 18002
= 1 17996
subst 18004 324 142 1984 18002
subst 6543 324 315 18003 18005
mp 316 17995 18006
intro 18007
mp 348 1984 18008
intro 18009
gen 18010
mp 327 17994 18011
intro 18012
dne 18013
mp 319 17988 18014
intro 18015
intro 18016
gen 18017
gen 18018
gen 18019
gen 18020
mp 493 17981 18021
intro 18022
= 294 183
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
imp 293 18028
imp 18029 89
imp 18030 89
all 18031
imp 18032 89
imp 486 18033
all 18034
= 8710 0
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
imp 8709 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
ind 486
+ 58 0
= 18047 0
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
imp 475 18052
imp 18053 89
spec 18043 0 1984
* 208 0
+ 18056 0
= 18057 0
spec 18049 0 1984
* 6 0
+ 18060 0
= 18061 1
mul0 208
law 18063
add0 18056
law 18065
subst 18062 18056 0 18064 18066
mp 18058 18059 18067
intro 18068
mp 18051 16432 18069
intro 18070
mp 18054 18055 18071
intro 18072
mp 18045 18046 18073
+ 264 5
= 18075 276
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
imp 5594 18080
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
mp 480 1984 1984
intro 18086
intro 18087
mp 482 1984 18088
intro 18089
dne 18090
+ 15036 5
= 18092 253
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
imp 8736 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
= 6 276
imp 18103 89
= 9469 253
imp 18105 89
all 18106
imp 18107 89
+ 264 183
= 18109 276
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
imp 18108 18114
imp 18115 89
spec 18100 6 1984
imp 14885 89
= 1080 5
imp 18119 89
all 18120
imp 18121 89
imp 18118 18122
imp 5610 18123
spec 225 6 1984
spec 18124 276 18125
mp 11113 18126 1984
mp 18104 18127 1984
mp 18108 1984 18128
+ 281 6
= 18130 183
spec 18111 1 1984
+ 261 183
= 18133 1
s 294
+ 261 17
s 18136
= 18137 208
refl 18135
law 18139
subst 18138 294 17 1984 18140
addS 281 5
law 18142
subst 18134 18135 183 18141 18143
mp 18131 18132 18144
intro 18145
mp 18113 18129 18146
intro 18147
mp 18116 18117 18148
intro 18149
mp 18102 1984 18150
intro 18151
+ 264 0
= 18153 276
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
imp 6483 18158
imp 18159 89
spec 18100 0 1984
spec 475 127 1984
mp 6483 1984 18162
* 276 208
+ 18164 0
= 18165 183
spec 18155 208 1984
* 253 6
+ 18168 0
= 18169 1
+ 281 276
+ 261 253
= 18172 1
+ 64 1
+ 64 183
= 18174 18175
= 1 253
subst 16502 6 276 1984 16716
refl 276
law 18179
subst 18177 276 6 18178 18180
+ 58 6
refl 18182
law 18183
subst 18176 6 276 18181 18184
subst 18173 18130 183 18144 18185
mulS 276 1
law 18187
add0 18164
law 18189
subst 18170 18164 18171 18188 18190
subst 18170 18171 183 18186 18191
mp 18166 18167 18192
intro 18193
mp 18157 18163 18194
intro 18195
mp 18160 18161 18196
intro 18197
mp 18102 1984 18198
intro 18199
mp 18104 18152 18200
intro 18201
dne 18202
mp 18102 1984 18203
intro 18204
gen 18205
mp 479 18091 18206
intro 18207
dne 18208
intro 18209
mp 293 1984 1984
intro 18211
intro 18212
mp 482 1984 18213
intro 18214
dne 18215
mp 293 18210 18216
mp 18085 1984 18217
intro 18218
gen 18219
mp 485 1984 18220
intro 18221
dne 18222
intro 18223
gen 18224
mp 18035 18074 18225
gen 18226
mp 488 18023 18227
intro 18228
gen 6865
mp 476 18229 18230
intro 18231
= 254 9430
imp 18233 89
all 18234
imp 18235 89
+ 9435 142
= 127 18237
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
imp 18236 18242
imp 18243 89
imp 9443 6270
imp 18244 18245
= 184 9393
imp 18247 89
all 18248
imp 18249 89
+ 9398 17
= 142 18251
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
imp 18250 18256
imp 18257 89
= 7 9393
imp 18259 89
all 18260
imp 18261 89
+ 9398 5
= 142 18263
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
imp 18262 18268
imp 18269 89
imp 18270 119
imp 18258 18271
all 18272
= 500 344
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
imp 342 18278
imp 18279 89
= 500 356
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
imp 355 18285
imp 18286 89
imp 18287 119
imp 18280 18288
all 18289
all 18290
all 18291
spec 369 5 1984
spec 18292 1 18293
spec 367 0 18294
spec 18273 17 18295
spec 18246 0 18296
mp 456 18297 1984
mp 386 18298 1984
intro 18299
mp 456 1984 1984
intro 18301
intro 18302
mp 458 1984 18303
intro 18304
dne 18305
mp 456 18300 18306
intro 18307
mp 443 1984 1984
intro 18309
intro 18310
mp 458 1984 18311
intro 18312
dne 18313
mp 443 18308 18314
intro 18315
mp 459 1984 1984
intro 18317
intro 18318
mp 461 1984 18319
intro 18320
dne 18321
mp 459 18316 18322
intro 18323
mp 461 1984 10183
intro 18325
dne 18326
mp 386 18324 18327
intro 18328
mp 462 18329 1984
mp 1216 1984 18330
intro 18331
gen 18332
mp 464 1984 18333
intro 18334
dne 18335
mp 1236 1984 18336
intro 18337
gen 18338
mp 467 1984 18339
intro 18340
dne 18341
intro 18342
gen 18343
gen 18344
mp 471 18232 18345
intro 18346
+ 851 17
= 18348 255
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
imp 342 18353
imp 18354 89
+ 12019 127
= 18356 500
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 11841 18361
imp 18362 89
= 7 2198
imp 18364 89
all 18365
imp 18366 89
+ 12019 5
= 18368 500
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
imp 18367 18373
imp 18374 89
imp 18375 1449
imp 18363 18376
+ 12031 17
= 18378 391
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
imp 11250 18383
imp 18384 89
= 7 11246
imp 18386 89
all 18387
imp 18388 89
+ 12031 5
= 18390 391
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 18389 18395
imp 18396 89
imp 18397 119
imp 18385 18398
all 18399
= 282 506
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 280 18405
imp 18406 89
= 294 506
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
imp 293 18412
imp 18413 89
imp 18414 119
imp 18407 18415
all 18416
all 18417
spec 306 142 1984
spec 18418 308 18419
spec 18400 5 18420
spec 18377 1 18421
+ 11224 5
= 500 18423
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 18367 18428
imp 18429 89
imp 18430 18375
+ 12053 5
= 18432 391
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 894 18437
imp 18438 89
imp 903 18439
all 18440
= 506 315
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
imp 313 18446
imp 18447 89
= 324 506
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
imp 313 18453
imp 18454 89
imp 18448 18455
all 18456
all 18457
spec 335 142 1984
spec 18458 127 18459
spec 18441 17 18460
spec 18431 5 18461
mp 351 18462 1984
mp 18355 18422 18463
spec 18431 1 18461
mp 363 18465 1984
mp 17934 18464 18466
intro 18467
intro 18468
gen 18469
gen 18470
gen 18471
gen 18472
gen 18473
mp 370 18347 18474
intro 18475
mp 321 1984 17984
intro 18477
dne 18478
mp 313 1984 18479
spec 18350 1 1984
= 17996 1
subst 18482 315 142 11785 18003
mp 325 18481 18483
intro 18484
mp 18352 1984 18485
intro 18486
gen 18487
mp 318 11778 18488
intro 18489
dne 18490
mp 328 18480 18491
intro 18492
intro 18493
gen 18494
gen 18495
gen 18496
gen 18497
mp 336 18476 18498
intro 18499
imp 266 89
all 18501
= 262 18136
= 3689 2238
= 142 127
imp 18504 18505
spec 6664 17 6665
spec 18506 261 18507
+ 15478 142
= 18509 1
= 500 1
+ 15036 127
+ 15478 127
= 18512 18513
imp 727 1449
imp 136 18515
spec 229 5 1984
spec 18516 1 18517
= 444 256
imp 18519 89
all 18520
imp 18521 89
= 254 501
imp 18523 89
all 18524
imp 18525 89
+ 572 127
= 18527 500
+ 15036 142
= 18529 500
imp 18530 219
imp 18528 18531
imp 18526 18532
= 6573 1115
imp 18534 89
all 18535
imp 18536 89
+ 2512 142
= 18538 391
* 501 1
+ 18540 255
= 18541 391
imp 18542 219
imp 18539 18543
imp 18537 18544
all 18545
= 6625 3018
imp 18547 89
all 18548
imp 18549 89
+ 3183 255
= 18551 506
* 1115 1
+ 18553 17
= 18554 506
imp 18555 219
imp 18552 18556
imp 18550 18557
all 18558
all 18559
= 254 3210
imp 18561 89
all 18562
imp 18563 89
+ 17115 127
= 18565 555
* 3018 1
+ 18567 17
= 18568 555
imp 18569 219
imp 18566 18570
imp 18564 18571
all 18572
all 18573
all 18574
all 6593
spec 274 255 1984
spec 18576 142 18577
spec 18575 17 18578
spec 18560 127 18579
spec 18546 1 18580
spec 18533 5 18581
mp 18522 18582 1984
mp 266 18583 1984
mp 263 18584 1984
mp 123 18518 18585
= 6573 501
imp 18587 89
all 18588
imp 18589 89
= 18509 500
= 18512 500
imp 18592 727
imp 18591 18593
imp 18590 18594
= 6625 1115
imp 18596 89
all 18597
imp 18598 89
+ 2512 255
= 18600 391
+ 18540 142
= 18602 391
imp 18603 219
imp 18601 18604
imp 18599 18605
all 18606
= 6638 3018
imp 18608 89
all 18609
imp 18610 89
+ 3183 500
= 18612 506
imp 18613 18556
imp 18611 18614
all 18615
all 18616
spec 18575 127 18578
spec 18617 17 18618
spec 18607 5 18619
spec 18595 1 18620
mp 260 18621 1984
mp 263 18622 1984
mp 266 18623 1984
mp 219 18586 18624
subst 1237 5 1 18625 3326
subst 1153 1 5 18626 6836
refl 18136
law 18628
subst 18514 5 1 18627 18629
= 1 18527
refl 265
law 18632
subst 18631 265 255 1984 18633
subst 18511 265 18136 18630 18634
subst 18510 255 18136 18635 1984
mp 18503 18508 18636
mp 17182 1984 18637
intro 18638
gen 18639
mp 18502 1984 18640
intro 18641
dne 18642
mp 37 1984 18643
intro 18644
gen 18645
mp 285 1984 18646
intro 18647
dne 18648
intro 18649
mp 298 1984 1984
intro 18651
intro 18652
mp 300 1984 18653
intro 18654
dne 18655
mp 298 18650 18656
intro 18657
mp 300 1984 18213
intro 18659
dne 18660
mp 293 18658 18661
intro 18662
mp 301 18663 1984
intro 18664
mp 286 1984 1984
intro 18666
intro 18667
mp 288 1984 18668
intro 18669
dne 18670
mp 286 18665 18671
intro 18672
intro 8752
intro 18674
mp 288 1984 18675
intro 18676
dne 18677
mp 280 18673 18678
intro 18679
mp 289 18680 1984
intro 18681
intro 18682
gen 18683
gen 18684
gen 18685
gen 18686
mp 307 18500 18687
intro 18688
s 18509
+ 18690 1
= 18691 18509
imp 18692 89
all 18693
imp 18694 89
spec 196 262 1984
+ 18527 1
= 18697 18509
imp 18698 89
all 18699
imp 18700 89
= 18691 18527
imp 18702 89
all 18703
imp 18704 89
+ 17786 255
s 18706
+ 18707 1
* 501 17
+ 18709 142
= 18708 18710
imp 18711 89
all 18712
imp 18713 89
+ 18710 1
= 18715 5
imp 18716 89
all 18717
imp 18718 89
= 18708 5
imp 18720 89
all 18721
imp 18722 89
imp 18719 18723
imp 18714 18724
* 1115 142
+ 18726 500
s 18727
+ 18728 1
= 18729 17
imp 18730 89
all 18731
imp 18732 89
= 18729 5
imp 18734 89
all 18735
imp 18736 89
imp 123 18737
imp 18733 18738
all 18739
s 262
spec 140 18741 1984
spec 18740 265 18742
spec 18725 262 18743
+ 15478 256
+ 18745 1
= 18746 18527
imp 18747 89
all 18748
imp 18749 89
= 18691 18745
imp 18751 89
all 18752
imp 18753 89
+ 17786 501
= 18708 18755
imp 18756 89
all 18757
imp 18758 89
+ 18755 1
= 18760 5
imp 18761 89
all 18762
imp 18763 89
imp 18764 18723
imp 18759 18765
spec 18740 18172 18742
spec 18766 265 18767
+ 15478 253
+ 18769 1
= 18770 18745
imp 18771 89
all 18772
imp 18773 89
= 18691 18769
imp 18775 89
all 18776
imp 18777 89
+ 17786 256
= 18708 18779
imp 18780 89
all 18781
imp 18782 89
+ 18779 1
= 18784 5
imp 18785 89
all 18786
imp 18787 89
imp 18788 18723
imp 18783 18789
+ 261 276
spec 18740 18791 18742
spec 18790 18172 18792
= 18741 18791
= 18690 1
imp 18795 18723
spec 125 18741 1984
spec 18796 18791 18797
= 1 18769
addS 261 127
law 18800
refl 18791
law 18802
subst 18799 18791 18741 18801 18803
mp 18794 18798 18804
mp 18778 18793 18805
+ 15478 1
= 18807 15478
imp 18808 89
all 18809
imp 18810 89
+ 17786 1
= 18812 17786
imp 18813 89
all 18814
imp 18815 89
+ 17786 5
= 18784 18817
imp 18818 89
all 18819
imp 18820 89
imp 6728 18821
imp 18816 18822
+ 18726 1
= 18824 18726
imp 18825 89
all 18826
imp 18827 89
+ 18726 17
+ 18829 1
+ 18726 5
= 18830 18831
imp 18832 89
all 18833
imp 18834 89
imp 123 18835
imp 18828 18836
all 18837
+ 10035 1
= 18839 127
imp 18840 89
all 18841
imp 18842 89
+ 10035 17
+ 18844 1
= 18845 150
imp 18846 89
all 18847
imp 18848 89
imp 123 18849
imp 18843 18850
all 18851
all 18852
spec 159 261 1984
spec 18853 261 18854
spec 18838 276 18855
spec 18823 253 18856
spec 107 261 1984
mp 18811 18857 18858
mp 260 18859 1984
mp 18774 18806 18860
mp 18754 18768 18861
+ 572 1
= 18863 18527
imp 18864 89
all 18865
imp 18866 89
= 18746 572
imp 18868 89
all 18869
imp 18870 89
= 18760 18709
imp 18872 89
all 18873
imp 18874 89
+ 18709 1
= 18876 5
imp 18877 89
all 18878
imp 18879 89
imp 18880 18764
imp 18875 18881
+ 18726 1115
+ 18883 1
= 18884 17
imp 18885 89
all 18886
imp 18887 89
= 18884 5
imp 18889 89
all 18890
imp 18891 89
imp 123 18892
imp 18888 18893
all 18894
spec 140 18172 1984
spec 18895 264 18896
spec 18882 265 18897
* 256 183
+ 18899 1
= 18900 572
imp 18901 89
all 18902
imp 18903 89
= 18746 18899
imp 18905 89
all 18906
imp 18907 89
* 501 276
= 18760 18909
imp 18910 89
all 18911
imp 18912 89
+ 18909 1
= 18914 5
imp 18915 89
all 18916
imp 18917 89
imp 18918 18764
imp 18913 18919
spec 18895 18168 18896
spec 18920 264 18921
= 18172 18168
= 18745 1
imp 18924 18764
spec 125 18172 1984
spec 18925 18168 18926
= 1 18899
mulS 253 5
law 18929
refl 18168
law 18931
subst 18928 18168 18172 18930 18932
mp 18923 18927 18933
mp 18908 18922 18934
= 18914 2512
imp 18936 89
all 18937
imp 18938 89
imp 5610 18939
imp 17785 18940
= 6638 1115
imp 18942 89
all 18943
imp 18944 89
* 1115 17
+ 18946 1
= 18947 3183
imp 18948 89
all 18949
imp 18950 89
imp 123 18951
imp 18945 18952
all 18953
= 9935 127
imp 18955 89
all 18956
imp 18957 89
* 3018 17
+ 18959 1
= 18960 163
imp 18961 89
all 18962
imp 18963 89
imp 123 18964
imp 18958 18965
all 18966
all 18967
spec 172 253 1984
spec 18968 253 18969
spec 18954 6 18970
spec 18941 1 18971
mp 17781 18972 17824
mp 201 18973 1984
mp 18904 18935 18974
mp 18871 18898 18975
= 265 265
spec 18865 17 1984
mp 18977 18978 18633
intro 18979
mp 18867 18976 18980
mp 18750 18862 18981
mp 18705 18744 18982
= 265 262
= 18527 1
imp 18985 18719
spec 125 265 1984
spec 18986 262 18987
= 1 18509
refl 262
law 18990
subst 18989 262 255 1984 18991
subst 18985 255 262 18992 1984
mp 18984 18988 18993
mp 18701 18983 18994
mp 18695 18696 18995
intro 18996
imp 219 89
spec 251 1 1984
spec 250 5 18999
mp 18998 19000 1984
mp 201 18997 19001
intro 19002
dne 19003
intro 19004
intro 19005
intro 19006
gen 19007
gen 19008
gen 19009
gen 19010
gen 19011
gen 19012
mp 275 18689 19013
intro 19014
imp 1153 89
spec 224 5 14180
mp 219 19017 8463
spec 16621 1 16622
subst 1153 1 5 1984 6836
mp 119 19019 19020
mp 123 1984 19021
intro 19022
mp 19016 19018 19023
intro 19024
gen 19025
gen 19026
mp 252 19015 19027
intro 19028
imp 132 89
= 236 235
= 235 5256
imp 19032 5665
imp 14860 19033
= 5256 236
imp 19035 1448
imp 11915 19036
all 19037
spec 241 5 1984
spec 19038 17 19039
spec 19034 1 19040
imp 16463 772
spec 221 17 1984
spec 19042 5 19043
mp 19030 19044 1984
mp 779 19041 19045
* 127 6
= 1 19047
refl 235
law 19049
subst 19048 235 236 1984 19050
mp 19031 19046 19051
subst 1237 5 17 19052 3326
mp 37 1984 19053
intro 19054
= 5256 235
imp 19056 17182
imp 147 19057
* 142 208
= 19059 236
imp 19060 6292
imp 8238 19061
all 19062
spec 241 17 1984
spec 19063 5 19064
spec 19058 1 19065
mp 132 19066 1984
mp 237 19067 1984
mp 37 1984 19068
intro 19069
mp 19030 19055 19070
intro 19071
dne 19072
intro 19073
gen 19074
gen 19075
gen 19076
mp 245 19029 19077
intro 19078
= 16068 0
= 142 143
= 1 12608
refl 2900
law 19083
subst 19082 2900 127 6019 19084
subst 19081 0 1 6837 19085
subst 8332 128 17 1984 19086
intro 19087
= 18174 0
= 13064 0
imp 19090 206
spec 233 64 1984
spec 19091 1 19092
+ 2334 5
= 19094 1
= 1 16472
mulS 1 5
law 19097
refl 16068
law 19099
subst 19096 16068 18174 19098 19100
subst 19095 16068 0 1984 19101
mp 19089 19093 19102
mp 206 19088 19103
intro 19104
+ 19047 16068
+ 19047 0
= 19106 19107
+ 1 16472
= 19109 2270
= 16472 0
imp 19110 19111
+ 1 16477
= 19113 13
= 16477 5
imp 19114 19115
all 19116
spec 46 16068 1984
spec 19117 0 19118
spec 19112 19047 19119
* 142 183
+ 19121 16472
= 19122 1
* 128 6
* 3445 183
= 19125 1
* 17 6
* 127 183
= 19128 1
+ 19121 0
= 1 19130
add0 19047
law 19132
refl 19107
law 19134
subst 19131 19107 19047 19133 19135
= 1 19121
refl 19047
law 19138
subst 19137 19047 19127 1984 19139
subst 19129 19047 19107 19136 19140
* 1 183
= 19125 19142
refl 19124
law 19144
subst 19143 128 17 1984 19145
subst 19126 19127 19107 19141 19146
+ 2227 127
+ 64 19148
+ 1 19149
= 1 19125
* 2238 2235
* 3714 3364
= 19153 1
+ 1 64
+ 19155 19148
+ 15130 1
+ 5 13064
= 19157 19158
spec 22 64 3733
spec 19159 19148 19160
* 1 2235
* 127 2235
+ 19162 19163
* 5 3364
* 142 3364
+ 19165 19166
= 19167 1
+ 19155 19163
+ 15130 19166
= 19170 19157
= 19166 1
spec 3690 2227 3691
+ 13227 163
+ 4847 161
= 19175 1
+ 127 163
+ 142 161
= 19178 143
refl 19177
law 19180
subst 19179 163 2227 5301 19181
= 19175 15415
spec 53 127 1984
refl 19174
law 19185
subst 19183 13227 127 19184 19186
subst 19176 19177 2228 19182 19187
* 142 371
+ 4847 1339
= 19189 19190
spec 15200 51 15201
spec 19191 5 19192
subst 19172 19174 2228 19188 19193
subst 19172 2228 19148 19173 19194
refl 19169
law 19196
subst 19171 19163 19148 19195 19197
+ 1 19166
= 19167 19199
= 19165 1
+ 52 64
+ 12439 2334
= 19203 2349
refl 19202
law 19205
subst 19204 52 1 12500 19206
spec 12507 5 12508
subst 19201 19202 19155 19207 19208
refl 19164
law 19210
subst 19200 19162 19155 19209 19211
subst 19168 19169 19156 19198 19212
* 3714 1
+ 59 1339
= 19214 19215
spec 79 127 12518
spec 19216 2235 19217
subst 19154 19164 19156 19213 19218
subst 19154 19156 19150 19161 19219
* 2238 6
* 3714 183
= 19222 19214
refl 19221
law 19224
subst 19223 6 2235 14899 19225
subst 19143 128 2238 3692 19145
subst 19126 19221 19152 19226 19227
subst 19126 19152 19150 19220 19228
subst 19151 19124 19150 19229 19145
+ 19148 19155
+ 1565 142
+ 19232 15130
= 19233 1
+ 64 127
+ 1 19235
+ 2227 19236
+ 2334 142
+ 5 19238
+ 1565 19239
= 19240 1
+ 2227 19235
+ 1 19242
+ 1565 19238
+ 5 19244
= 19245 8
+ 1565 13064
+ 2334 14333
= 19247 19248
spec 15307 64 15308
spec 19249 127 19250
refl 19243
law 19252
subst 19246 19242 19149 19251 19253
spec 15307 1 15308
spec 14335 19235 19255
subst 19241 19243 19150 19254 19256
+ 127 19155
+ 2227 19258
+ 142 15130
+ 1565 19260
= 19261 14333
= 19260 1
+ 127 64
+ 1 19264
+ 142 2334
+ 5 19266
= 19267 8
spec 3690 64 3691
refl 19265
law 19270
subst 19268 19264 19235 19269 19271
spec 3428 64 12836
subst 19263 19265 19236 19272 19273
refl 19259
law 19275
subst 19262 19258 19236 19274 19276
+ 19232 1
+ 1565 143
= 19278 19279
+ 1791 5
+ 19281 1
= 19282 15303
all 19283
spec 23 2227 1984
spec 19284 127 19285
spec 19280 19155 19286
subst 19234 19259 19237 19277 19287
subst 19234 19237 19150 19257 19288
+ 19148 16068
+ 19232 16472
= 19291 19278
= 16472 1
= 16472 59
subst 19294 6 2235 14899 19100
subst 19293 19162 19155 19209 19295
refl 19290
law 19297
subst 19292 16068 19155 19296 19298
= 19122 19109
= 19121 1
= 19121 1339
subst 19302 6 2235 14899 19139
subst 19301 19163 19148 19195 19303
refl 19106
law 19305
subst 19300 19047 19148 19304 19306
subst 19123 19290 19231 19299 19307
subst 19123 19231 19150 19289 19308
subst 19123 19150 19124 19230 19309
subst 19123 19124 19107 19147 19310
mp 19108 19120 19311
mp 19080 19105 19312
mp 17182 1984 19313
intro 19314
gen 19315
mp 131 1984 19316
intro 19317
dne 19318
intro 19319
intro 19320
gen 19321
gen 19322
gen 19323
mp 242 19079 19324
intro 19325
+ 5 208
= 19327 0
= 208 0
imp 19328 19329
imp 232 19330
all 19331
= 2270 0
imp 19333 6813
ind 232
mp 19334 19335 6829
= 9 0
nz 8
law 19338
s 18
= 19340 1
+ 17 6
= 1 19342
addS 5 1
law 19344
refl 19327
law 19346
subst 19343 19327 9 19345 19347
subst 19341 19327 0 1984 19348
mp 19337 19339 19349
intro 19350
dne 19351
intro 19352
intro 19353
gen 19354
mp 19332 19336 19355
gen 19356
mp 234 19326 19357
intro 19358
spec 11164 1 11165
spec 5612 5 19360
spec 9819 1 9820
mp 123 19362 1984
mp 202 19363 1984
mp 201 19361 19364
mp 219 19365 1984
mp 11150 11151 19366
intro 19367
dne 19368
intro 19369
intro 19370
gen 19371
gen 19372
mp 230 19359 19373
intro 19374
mp 207 16383 1984
= 254 127
imp 19377 89
all 19378
imp 19379 89
spec 19378 1 1984
+ 253 5
= 19382 1
= 1 148
refl 150
law 19385
subst 19384 150 17 1984 19386
subst 1217 17 150 19387 6873
= 19382 143
+ 3366 1
+ 3421 5
= 19391 1
+ 3421 1
= 19393 3697
spec 14348 127 14349
spec 19394 1 19395
subst 19392 3424 3681 3695 19396
= 19382 13
refl 444
law 19399
subst 19398 276 3366 13388 19400
subst 19383 19390 3681 19397 19401
subst 19383 3681 3678 3712 19402
subst 19389 208 5 8705 19403
subst 19383 150 17 19388 19404
mp 5603 19381 19405
intro 19406
mp 19380 1984 19407
intro 19408
gen 19409
mp 211 19376 19410
intro 19411
dne 19412
mp 5606 1984 19413
intro 19414
= 127 128
subst 19416 0 1 6837 2906
subst 6270 25 5 1984 19417
mp 37 1984 19418
intro 19419
dne 19420
mp 5606 1984 19421
intro 19422
mp 207 19415 19423
intro 19424
dne 19425
mp 5606 1984 19426
intro 19427
gen 19428
mp 122 1984 19429
intro 19430
dne 19431
intro 19432
intro 19433
gen 19434
gen 19435
mp 226 19375 19436
intro 19437
imp 201 89
= 8 183
imp 19440 89
all 19441
imp 19442 89
imp 19439 19443
all 19444
imp 221 19445
all 19446
imp 112 89
imp 19448 1189
all 19449
ind 221
mp 112 1984 6766
intro 19452
dne 19453
intro 19454
gen 19455
mp 19450 19451 19456
spec 190 1 1984
spec 189 17 19458
spec 19042 1 1984
imp 936 6515
spec 190 17 1984
spec 19461 1 19462
mp 136 19463 1984
subst 6487 208 5 8705 19464
mp 5606 1984 19465
intro 19466
mp 735 19460 19467
mp 727 19459 19468
subst 16459 208 5 8705 19469
mp 5510 1984 19470
intro 19471
gen 19472
mp 211 19376 19473
intro 19474
dne 19475
mp 19443 1984 19476
intro 19477
spec 112 6 1984
subst 16392 0 1 6837 19479
mp 19443 1984 19480
intro 19481
mp 207 19478 19482
intro 19483
dne 19484
intro 19485
gen 19486
intro 19487
gen 19488
mp 19447 19457 19489
mp 222 19438 19490
intro 19491
imp 19329 89
= 6 208
imp 19494 89
all 19495
imp 19496 89
imp 19493 19497
imp 213 19498
all 19499
imp 6813 89
= 0 208
imp 19502 89
all 19503
imp 19504 89
imp 19501 19505
ind 213
mp 6813 1984 5637
intro 19508
dne 19509
intro 19510
mp 19506 19507 19511
= 208 208
spec 19495 1 1984
refl 208
law 19515
mp 19513 19514 19516
intro 19517
intro 19518
intro 19519
gen 19520
mp 19500 19512 19521
mp 214 19492 19522
intro 19523
mp 201 19361 1984
spec 125 1 1984
spec 124 5 19526
subst 1237 5 1 1984 3326
mp 1153 19527 19528
mp 219 19525 19529
mp 11150 11151 19530
intro 19531
intro 19532
gen 19533
gen 19534
mp 205 19524 19535
intro 19536
nz 1
law 19538
= 19327 2272
+ 1 6
= 19541 2270
= 6 0
imp 19542 19543
+ 1 183
= 19545 13
= 183 5
imp 19546 19547
all 19548
spec 46 208 1984
spec 19549 0 19550
spec 19544 5 19551
= 19342 1
subst 14870 5 2272 2912 1984
+ 17 2235
= 19555 1
+ 17 371
= 19557 14879
spec 12677 51 12678
spec 19558 1 19559
subst 19556 3719 14867 14877 19560
= 19342 25
subst 19562 208 371 2286 19347
subst 19553 3718 14867 19561 19563
subst 19553 14867 7 14904 19564
subst 19553 7 2272 19554 19565
mp 19540 19552 19566
mp 19329 19539 19567
mp 89 1984 19568
intro 19569
gen 19570
mp 194 1984 19571
intro 19572
dne 19573
intro 19574
gen 19575
mp 197 19537 19576
intro 19577
spec 6549 1 1984
+ 276 5
= 19580 208
= 1 150
refl 25
law 19583
subst 19582 25 5 1984 19584
subst 1237 5 25 19585 3326
= 19580 1
+ 51 42
s 25
s 150
= 1 19590
= 19590 1
+ 42 51
+ 7718 51
= 19594 1
+ 1 3364
spec 3720 17 3722
+ 1 3394
+ 5 3396
= 19599 8
refl 19598
law 19601
subst 19600 3394 3364 3395 19602
+ 7718 1
= 19604 12675
spec 22 17 3733
spec 19605 51 19606
subst 19595 19598 19596 19603 19607
subst 19595 19596 19588 19597 19608
s 42
= 1 19594
+ 42 0
s 19612
+ 7718 0
s 19614
= 19615 208
add0 42
law 19617
refl 19613
law 19619
subst 19616 19612 42 19618 19620
addS 42 0
law 19622
subst 19595 19613 19610 19621 19623
refl 19593
law 19625
subst 19611 19593 19610 19624 19626
= 19590 208
refl 19589
law 19629
subst 19628 25 42 7753 19630
subst 19592 19610 19593 19627 19631
subst 19592 19593 19588 19609 19632
subst 19591 19589 19588 19633 19630
+ 3366 5
= 19635 1
+ 51 150
= 19637 371
refl 14879
law 19639
subst 19638 25 42 7753 19640
= 19390 3424
spec 14348 17 14349
spec 19642 1 19643
subst 19636 14879 19588 19641 19644
= 19580 13
refl 184
law 19647
subst 19646 183 3364 3411 19648
subst 19587 14878 19588 19645 19649
subst 19587 19588 19589 19634 19650
subst 19581 25 5 19586 19651
mp 185 19579 19652
intro 19653
mp 6551 1984 19654
intro 19655
gen 19656
mp 122 1984 19657
intro 19658
dne 19659
intro 19660
gen 19661
gen 19662
mp 191 19578 19663
intro 19664
spec 145 1 1984
+ 128 5
= 19667 18
= 3446 128
= 3445 127
imp 19669 19670
= 10604 8
= 10603 5
imp 19672 19673
all 19674
spec 40 128 1984
spec 19675 17 19676
spec 19671 5 19677
+ 3445 17
= 19679 1
+ 1 7718
+ 148 5
= 1 19682
= 19682 1
+ 3359 5
= 19685 1
+ 5 2238
spec 32 127 12693
+ 17 3445
= 19689 25
refl 12675
law 19691
subst 19690 128 2238 3692 19692
+ 3359 1
+ 17 143
= 19694 19695
spec 12348 127 12349
spec 19696 1 19697
subst 19686 12675 19687 19693 19698
subst 19686 19687 19681 19688 19699
= 19682 13
refl 174
law 19702
subst 19701 150 7718 8041 19703
subst 19684 19604 19681 19700 19704
subst 19683 174 19681 19705 19703
+ 2238 5
+ 3714 17
= 19708 1
+ 1 150
+ 5 148
= 19711 8
refl 19710
law 19713
subst 19712 150 7718 8041 19714
spec 3732 5 3734
subst 19709 19710 19681 19715 19716
= 19679 42
refl 19667
law 19719
subst 19718 128 2238 3692 19720
subst 19680 19707 19681 19717 19721
subst 19680 19681 174 19706 19722
subst 19680 174 18 1984 19723
mp 19668 19678 19724
mp 129 19666 19725
intro 19726
mp 147 1984 19727
intro 19728
gen 19729
mp 177 1984 19730
intro 19731
dne 19732
intro 19733
gen 19734
gen 19735
gen 19736
mp 182 19665 19737
intro 19738
+ 1832 1
= 19740 161
imp 19741 89
all 19742
imp 19743 89
* 500 142
+ 19745 1
= 19746 1832
imp 19747 89
all 19748
imp 19749 89
+ 2227 1339
+ 1832 19751
= 19752 161
spec 19748 19751 1984
+ 1565 64
+ 19745 19755
= 19756 2261
= 1 12237
refl 856
law 19759
subst 19758 856 142 1984 19760
subst 6086 142 856 19761 6672
* 12237 5
+ 1565 19763
+ 19745 19764
* 12237 1
= 19765 19766
= 1 3445
subst 19768 128 17 1984 3518
subst 1217 17 128 19769 6873
= 19765 1
+ 2227 1791
+ 4418 19772
+ 64 19773
* 856 128
* 12237 3445
= 1 19776
= 19776 1
+ 5 255
* 19779 2238
+ 17 500
* 19781 3714
= 19782 1
+ 64 2227
+ 4418 1791
+ 19784 19785
+ 2334 1565
+ 7474 2302
+ 19787 19788
= 19789 1
+ 2227 19785
+ 64 19791
+ 1565 19788
+ 2334 19793
= 19794 13064
+ 1565 12318
+ 7474 14333
= 19796 19797
spec 15307 4418 15308
spec 19798 1791 19799
refl 19792
law 19801
subst 19795 19791 19773 19800 19802
+ 19787 1
= 19804 19248
spec 13174 2227 13175
spec 19805 19785 19806
subst 19790 19792 19774 19803 19807
* 5 2238
* 255 2238
+ 19809 19810
* 17 3714
* 500 3714
+ 19812 19813
= 19814 1
+ 19784 19810
+ 19787 19813
= 19817 19804
= 19813 1
+ 1306 1832
+ 3962 19745
= 19821 1
+ 4418 1832
+ 7474 19745
= 19824 12318
spec 12897 127 12898
refl 19823
law 19827
subst 19825 1832 1791 19826 19828
+ 1 19745
= 19821 19830
refl 19820
law 19832
subst 19831 1306 4418 12899 19833
subst 19822 19823 19785 19829 19834
spec 8512 1 8513
spec 3965 127 19836
subst 19819 19820 19785 19835 19837
refl 19816
law 19839
subst 19818 19810 19785 19838 19840
+ 1 19813
= 19814 19842
= 19812 1
+ 59 2227
+ 69 1565
= 19846 15152
refl 19845
law 19848
subst 19847 59 64 14393 19849
spec 12455 1 12456
spec 72 127 19851
subst 19844 19845 19784 19850 19852
refl 19811
law 19854
subst 19843 19809 19784 19853 19855
subst 19815 19816 19786 19841 19856
* 19781 1
+ 70 3963
= 19858 19859
* 150 1
+ 701 59
= 19861 19862
all 19863
spec 80 5 1984
spec 19864 255 19865
spec 19860 2238 19866
subst 19783 19811 19786 19857 19867
subst 19783 19786 19774 19808 19868
* 19779 128
* 19781 3445
= 19871 19858
refl 19870
law 19873
subst 19872 128 2238 3692 19874
* 1 3445
= 19776 19876
spec 7822 5 7823
refl 19775
law 19879
subst 19877 856 19779 19878 19880
subst 19778 19870 19780 19875 19881
subst 19778 19780 19774 19869 19882
subst 19777 19775 19774 19883 19880
+ 4418 2227
+ 64 19885
+ 1791 19886
+ 7474 1565
+ 2334 19888
+ 2302 19889
= 19890 1
+ 1791 19885
+ 64 19892
+ 2302 19888
+ 2334 19894
= 19895 13064
= 19894 1
+ 1791 2227
+ 4418 19898
+ 2302 1565
+ 7474 19900
= 19901 12318
+ 2302 1
+ 1 2302
= 19903 19904
spec 15 1791 1984
spec 19905 2227 19906
refl 19899
law 19908
subst 19902 19898 19772 19907 19909
+ 2302 12318
+ 7474 19903
= 19911 19912
+ 1780 8
+ 1780 1
+ 5 19915
= 19914 19916
all 19917
spec 34 1791 1984
spec 19918 4418 19919
spec 19913 2227 19920
subst 19897 19899 19773 19910 19921
refl 19893
law 19923
subst 19896 19892 19773 19922 19924
+ 2302 13064
+ 2334 19903
= 19926 19927
spec 19918 64 19919
spec 19928 19885 19929
subst 19891 19893 19774 19925 19930
* 856 1
+ 2227 19932
+ 1791 19933
+ 2302 19764
= 19935 19903
= 19764 1
+ 64 4418
+ 2227 19938
+ 2334 7474
+ 1565 19940
= 19941 1
+ 2227 4418
+ 64 19943
+ 1565 7474
+ 2334 19945
= 19946 13064
spec 15153 4418 15154
refl 19944
law 19949
subst 19947 19943 19885 19948 19950
spec 19249 4418 19250
subst 19942 19944 19886 19951 19952
= 19764 14333
= 19763 1
* 19779 1
* 19781 5
= 19957 1
+ 59 1306
+ 69 3962
= 19960 1
+ 64 1306
+ 2334 3962
= 19963 13064
refl 19962
law 19965
subst 19964 1306 4418 12899 19966
= 19960 8483
refl 19959
law 19969
subst 19968 59 64 14393 19970
subst 19961 19962 19938 19967 19971
spec 19860 1 19866
subst 19958 19959 19938 19972 19973
= 19763 64
refl 19932
law 19976
subst 19975 856 19779 19878 19977
subst 19955 19956 19938 19974 19978
refl 19933
law 19980
subst 19954 19932 19938 19979 19981
subst 19937 19939 19886 19953 19982
refl 19934
law 19984
subst 19936 19933 19886 19983 19985
+ 1 19764
= 19765 19987
+ 1832 19933
refl 19989
law 19990
subst 19988 1832 1791 19826 19991
subst 19771 19934 19887 19986 19992
subst 19771 19887 19774 19931 19993
subst 19771 19774 19775 19884 19994
subst 19767 128 17 19770 19995
subst 19757 856 142 19762 19996
mp 19753 19754 19997
intro 19998
mp 19750 1984 19999
intro 20000
gen 20001
mp 131 1984 20002
intro 20003
dne 20004
mp 19744 1984 20005
intro 20006
gen 20007
mp 146 1984 20008
intro 20009
dne 20010
intro 20011
intro 20012
gen 20013
gen 20014
gen 20015
gen 20016
mp 173 19739 20017
intro 20018
+ 1742 1
= 20020 148
imp 20021 89
all 20022
imp 20023 89
+ 1745 1
= 20025 1742
imp 20026 89
all 20027
imp 20028 89
+ 1742 8
= 20030 148
spec 20027 8 1984
+ 1745 18
= 20033 2238
+ 12237 1
= 20033 20035
= 20033 1
+ 5 3418
+ 1 20038
+ 856 128
+ 12237 3445
= 1 20041
= 20041 1
+ 19779 2238
+ 19781 3714
= 20045 1
+ 1 3418
+ 5 20047
spec 32 3418 12693
+ 255 2238
+ 5 20050
+ 500 3714
+ 17 20052
= 20053 25
= 20052 1
+ 1 1742
+ 5 1745
= 20057 8
spec 7822 127 7823
refl 20056
law 20060
subst 20058 1742 3418 20059 20061
+ 391 8
+ 5 7951
= 20063 20064
all 20065
spec 34 255 1984
spec 20066 1 20067
spec 3386 127 20068
subst 20055 20056 20047 20062 20069
refl 20051
law 20071
subst 20054 20050 20047 20070 20072
+ 19781 1
+ 17 3384
= 20074 20075
spec 12348 255 12349
spec 20076 2238 20077
subst 20046 20051 20048 20073 20078
subst 20046 20048 20039 20049 20079
+ 19779 128
+ 19781 3445
= 20082 20074
refl 20081
law 20084
subst 20083 128 2238 3692 20085
+ 1 3445
= 20041 20087
refl 20040
law 20089
subst 20088 856 19779 19878 20090
subst 20043 20081 20044 20086 20091
subst 20043 20044 20039 20080 20092
subst 20042 20040 20039 20093 20090
+ 3418 13
+ 142 500
+ 20096 8164
= 20097 1
+ 1 19779
+ 127 20099
+ 5 19781
+ 142 20101
= 20102 1
+ 127 19779
+ 1 20104
+ 142 19781
+ 5 20106
= 20107 8
+ 142 25
= 20109 19695
spec 3702 5 3703
spec 20110 255 20111
refl 20105
law 20113
subst 20108 20104 20038 20112 20114
spec 3428 19779 12836
subst 20103 20105 20039 20115 20116
+ 255 13
+ 127 20118
+ 500 8164
+ 142 20120
= 20121 143
= 20120 1
+ 1 856
+ 5 12237
= 20125 8
refl 20124
law 20127
subst 20126 856 19779 19878 20128
spec 3386 5 20068
subst 20123 20124 20099 20129 20130
refl 20119
law 20132
subst 20122 20118 20099 20131 20133
+ 20096 1
+ 142 3384
= 20135 20136
= 8230 3699
all 20138
spec 23 127 1984
spec 20139 255 20140
spec 20137 13 20141
subst 20098 20119 20100 20134 20142
subst 20098 20100 20039 20117 20143
+ 3418 8
+ 20096 18
= 20146 20135
refl 20145
law 20148
subst 20147 8 13 8186 20149
+ 1 18
= 20033 20151
refl 20030
law 20153
subst 20152 1742 3418 20059 20154
subst 20037 20145 20095 20150 20155
subst 20037 20095 20039 20144 20156
subst 20037 20039 20040 20094 20157
subst 20036 128 17 19770 20158
subst 20034 856 142 19762 20159
mp 20031 20032 20160
intro 20161
mp 20029 1984 20162
intro 20163
gen 20164
mp 131 1984 20165
intro 20166
dne 20167
mp 20024 1984 20168
intro 20169
gen 20170
mp 146 1984 20171
intro 20172
dne 20173
intro 20174
intro 20175
gen 20176
gen 20177
gen 20178
gen 20179
mp 160 20019 20180
intro 20181
= 3426 17
spec 6532 8 1984
+ 255 18
= 20185 1
= 20185 13
= 1 10603
subst 20188 3445 127 1984 10736
refl 127
law 20190
subst 5928 127 3445 20189 20191
+ 1 3714
+ 10603 5
= 1 20194
= 20194 1
+ 10915 5
= 20197 1
+ 5 3689
spec 32 142 12693
+ 17 856
= 20201 25
spec 3374 1 3375
refl 3427
law 20204
subst 20202 143 3689 20203 20205
+ 10915 1
+ 17 3372
= 20207 20208
spec 12348 142 12349
spec 20209 1 20210
subst 20198 3427 20199 20206 20211
subst 20198 20199 20193 20200 20212
= 20194 13
spec 3374 5 3375
refl 3446
law 20216
subst 20214 3445 3714 20215 20217
subst 20196 3731 20193 20213 20218
subst 20195 3446 20193 20219 20217
+ 142 13
+ 255 8164
= 20222 1
+ 5 10603
= 20224 8
refl 20087
law 20226
subst 20225 3445 3714 20215 20227
spec 3387 1 3388
spec 3701 5 20229
subst 20223 20087 20193 20228 20230
= 20185 3372
refl 3426
law 20233
subst 20232 8 13 8186 20234
subst 20186 20221 20193 20231 20235
subst 20186 20193 3446 20220 20236
subst 20187 3445 127 20192 20237
subst 20186 128 17 19770 20238
mp 20183 20184 20239
intro 20240
mp 6534 1984 20241
intro 20242
gen 20243
mp 131 1984 20244
intro 20245
dne 20246
mp 11915 1984 20247
intro 20248
gen 20249
mp 131 1984 20250
intro 20251
dne 20252
intro 20253
intro 20254
gen 20255
gen 20256
gen 20257
mp 141 20182 20258
intro 20259
= 2272 1
spec 121 0 1984
= 2899 1
subst 20263 5 1 1984 2909
mp 20261 20262 20264
intro 20265
intro 20266
gen 20267
gen 20268
mp 126 20260 20269
intro 20270
= 2264 208
spec 115 51 1984
subst 1151 208 371 2286 19516
subst 2269 371 208 20274 2266
mp 20272 20273 20275
intro 20276
gen 20277
mp 118 20271 20278
intro 20279
spec 110 1 1984
mp 3 20281 6221
intro 20282
gen 20283
mp 113 20280 20284
intro 20285
= 2270 1
spec 105 0 1984
mp 20287 20288 2276
intro 20289
gen 20290
mp 108 20286 20291
intro 20292
* 1 0
= 20294 0
spec 100 0 1984
mul0 1
law 20297
mp 20295 20296 20298
intro 20299
gen 20300
mp 103 20293 20301
intro 20302
spec 95 1 1984
mp 56 20304 12960
intro 20305
gen 20306
mp 98 20303 20307
intro 20308
spec 90 51 1984
mp 53 20310 12500
intro 20311
gen 20312
mp 93 20309 20313
intro 20314
* 69 208
* 17 236
= 20316 20317
imp 84 20318
all 20319
* 59 0
* 5 20294
= 20321 20322
ind 84
* 69 0
= 20325 1
= 6007 70
= 1 6815
refl 20294
law 20329
subst 20328 20294 0 20298 20330
refl 6815
law 20332
subst 20327 0 20294 20331 20333
= 1 6007
mul0 5
law 20336
subst 20335 6815 0 20337 20333
subst 2794 6815 20322 20334 20338
mul0 59
law 20340
subst 20326 0 20322 20339 20341
mp 20323 20324 20342
* 757 6
= 20344 1
+ 82 69
* 757 5
+ 20347 757
= 20348 1
+ 83 69
+ 15549 757
= 20351 1
+ 59 5
* 17 20353
+ 69 17
* 127 20355
= 20356 701
= 1 19127
mulS 5 1
law 20359
refl 236
law 20361
subst 20358 236 20353 20360 20362
refl 20354
law 20364
subst 20357 20353 236 20363 20365
= 1 20356
* 127 1202
+ 15549 701
= 20368 20369
spec 13237 59 13238
spec 20370 5 20371
subst 20367 20354 20350 20372 20365
subst 20352 20354 20317 20366 20373
= 20348 14679
refl 20346
law 20376
subst 20375 82 83 1984 20377
subst 20349 20350 20317 20374 20378
mulS 69 1
law 20380
subst 20345 20346 20317 20379 20381
intro 20382
gen 20383
mp 20320 20343 20384
gen 20385
gen 20386
mp 87 20315 20387
intro 20388
* 1691 5
= 20390 1
* 1 18
* 5 1691
= 20393 1
+ 2224 64
+ 2227 2334
= 20396 1
+ 70 64
+ 163 2334
= 20399 5967
spec 66 1 1984
spec 65 5 20401
refl 20398
law 20403
subst 20400 64 59 20402 20404
= 20396 2349
spec 65 17 20401
refl 20395
law 20408
subst 20406 2224 70 20407 20409
subst 20397 20398 77 20405 20410
* 5 128
+ 2227 59
= 20412 20413
spec 73 17 12492
spec 20414 5 20415
subst 20394 20395 77 20411 20416
* 1691 1
* 1 1691
= 20418 20419
spec 66 18 1984
spec 20420 1 20421
subst 20391 20392 77 20417 20422
gen 20423
gen 20424
gen 20425
mp 81 20389 20426
intro 20427
* 17 19327
+ 69 235
= 20429 20430
imp 72 20431
all 20432
* 5 2270
+ 59 6815
= 20434 20435
ind 72
* 17 2272
= 20438 1
= 69 1
+ 59 0
+ 69 0
= 20442 1202
refl 20441
law 20444
subst 20443 0 6815 20338 20445
= 1 20442
add0 59
law 20448
subst 20447 20441 59 20449 20445
subst 20440 20441 20435 20446 20450
= 20438 70
refl 20434
law 20453
subst 20452 2270 1 2276 20454
subst 20439 59 20435 20451 20455
mp 20436 20437 20456
* 127 19342
= 20458 1
* 17 9
* 127 19340
= 20461 1
+ 68 17
* 127 18
+ 20464 127
= 20465 1
+ 71 17
+ 757 163
+ 20468 127
= 20469 1
+ 70 17
+ 69 20471
+ 163 127
+ 757 20473
= 20474 1402
mulS 17 1
law 20476
subst 19048 235 20471 20477 19050
refl 20472
law 20479
subst 20475 20471 235 20478 20480
+ 20468 1
+ 757 5967
= 20482 20483
+ 6273 1
+ 1433 8
= 20485 20486
all 20487
spec 23 69 1984
spec 20488 70 20489
spec 20484 17 20490
subst 20470 20472 20430 20481 20491
= 20465 2238
refl 20463
law 20494
subst 20493 68 71 1984 20495
subst 20466 20467 20430 20492 20496
mulS 17 8
law 20498
subst 20462 20463 20430 20497 20499
= 20458 701
refl 20429
law 20502
subst 20501 19327 9 19345 20503
subst 20459 20460 20430 20500 20504
intro 20505
gen 20506
mp 20433 20457 20507
gen 20508
gen 20509
mp 75 20428 20510
intro 20511
= 236 2333
imp 65 20513
all 20514
= 20294 48
ind 65
= 6815 1
subst 20518 0 48 2189 20298
mp 20516 20517 20519
= 19127 1
= 20355 1
spec 62 1 1984
spec 61 5 20523
subst 2339 2333 2337 20524 2360
= 20355 42
refl 20353
law 20527
subst 20526 59 64 1984 20528
subst 20522 2337 2333 20525 20529
subst 20521 20353 2333 20530 20360
intro 20531
gen 20532
mp 20515 20520 20533
gen 20534
mp 67 20512 20535
intro 20536
* 6 208
+ 236 208
= 20538 20539
imp 61 20540
all 20541
+ 20294 0
= 18056 20543
ind 61
= 18060 1
+ 6815 0
= 1 20547
add0 20294
law 20549
refl 20543
law 20551
subst 20548 20543 20294 20550 20552
subst 2794 20294 20543 20553 20331
subst 20546 0 20543 20554 18064
mp 20544 20545 20555
* 183 6
= 20557 1
+ 6563 183
= 20559 1
+ 60 6
+ 69 5
+ 20562 183
= 20563 1
+ 60 5
s 20565
+ 20562 17
s 20567
= 20568 1
+ 20353 1
s 20570
+ 20355 5
s 20572
= 20573 1
+ 20353 208
+ 20355 6
= 20576 19541
refl 20575
law 20578
subst 20577 20353 236 20363 20579
= 1 20576
addS 20353 1
law 20582
subst 20581 20575 20571 20583 20579
subst 20574 20575 20539 20580 20584
= 20568 208
+ 20562 1
+ 1202 5
= 20587 20588
+ 839 1
+ 1402 5
= 20590 20591
all 20592
spec 29 59 1984
spec 20593 1 20594
spec 20589 5 20595
refl 20566
law 20597
subst 20586 20565 20570 20596 20598
subst 20569 20571 20539 20585 20599
addS 60 5
law 20601
subst 20564 20566 20539 20600 20602
= 20559 19545
subst 20604 58 60 1984 18184
subst 20560 20561 20539 20603 20605
mulS 6 1
law 20607
subst 20558 18182 20539 20606 20608
intro 20609
gen 20610
mp 20542 20556 20611
gen 20612
mp 63 20537 20613
intro 20614
* 51 208
= 20616 208
imp 56 20617
all 20618
= 16872 0
ind 56
mp 20620 20621 16952
* 51 6
= 20623 1
+ 55 51
+ 372 51
= 20626 1
+ 55 0
s 20628
+ 372 0
s 20630
= 20631 1
s 55
= 373 208
refl 20633
law 20635
subst 20634 55 1 1984 20636
= 20631 208
add0 55
law 20639
refl 20629
law 20641
subst 20638 20628 55 20640 20642
subst 20632 20633 208 20637 20643
addS 55 0
law 20645
subst 20627 20629 208 20644 20646
mulS 51 1
law 20648
subst 20624 20625 208 20647 20649
intro 20650
gen 20651
mp 20619 20622 20652
mp 57 20615 20653
intro 20654
= 12439 1
+ 20294 1
+ 6815 5
= 20658 1
= 20658 13
refl 20657
law 20661
subst 20660 20294 0 20298 20662
subst 20659 2 1 6221 20663
mulS 1 0
law 20665
subst 20656 20657 1 20664 20666
gen 20667
mp 54 20655 20668
intro 20669
* 0 208
= 20671 0
imp 49 20672
all 20673
* 0 0
= 20675 0
ind 49
mul0 0
law 20678
mp 20676 20677 20679
* 0 6
= 20681 1
+ 48 0
+ 2164 0
= 20684 1
add0 48
law 20686
subst 20685 48 0 1984 20687
mulS 0 1
law 20689
subst 20682 20683 0 20688 20690
intro 20691
gen 20692
mp 20674 20680 20693
mp 50 20670 20694
intro 20695
= 128 25
imp 20697 17182
= 143 8
imp 20699 6292
all 20700
spec 40 17 1984
spec 20701 5 20702
spec 20698 1 20703
= 150 1
= 7718 1
spec 14 5 2265
subst 20706 13 8 20707 1984
subst 20705 42 8 20708 7753
mp 36 20704 20709
intro 20710
gen 20711
gen 20712
gen 20713
mp 47 20696 20714
intro 20715
+ 17 208
= 20717 19327
imp 20718 37
imp 38 20719
all 20720
= 2272 2270
imp 20722 119
ind 38
subst 20263 2270 1 2276 1984
subst 1449 2272 1 20725 2912
intro 20726
mp 20723 20724 20727
= 19589 9
inj 25 8
law 20730
+ 127 6
= 20732 1
subst 20733 19327 9 19345 1984
= 1 20732
addS 17 1
law 20736
refl 20717
law 20738
subst 20735 20717 19589 20737 20739
subst 19592 20717 9 20734 20740
mp 20729 20731 20741
mp 36 1984 20742
intro 20743
intro 20744
gen 20745
mp 20721 20728 20746
gen 20747
gen 20748
mp 41 20716 20749
intro 20750
+ 127 18
= 20752 1
+ 1691 5
= 20754 1
+ 8164 1
+ 8284 1
= 20757 13091
spec 12348 17 12349
spec 20758 1 20759
= 20754 13
spec 2239 5 2240
refl 19
law 20763
subst 20761 18 8164 20762 20764
subst 20755 20756 31 20760 20765
= 1 20754
+ 1691 1
= 20768 13090
spec 3448 5 3449
spec 20769 1 20770
subst 20767 19 20 20771 20764
subst 20753 19 31 20766 20772
gen 20773
gen 20774
gen 20775
mp 35 20751 20776
intro 20777
+ 17 13
+ 150 17
= 1 20780
spec 3448 1 3449
spec 12347 5 20782
refl 26
law 20784
subst 20781 26 20779 20783 20785
= 20752 128
refl 20
law 20788
subst 20787 8 13 8186 20789
subst 20753 20779 26 20786 20790
subst 20755 20 26 20791 20771
gen 20792
gen 20793
gen 20794
mp 30 20778 20795
intro 20796
+ 18 208
+ 17 19327
= 20798 20799
imp 21 20800
all 20801
+ 8 0
+ 5 2270
= 20803 20804
ind 21
+ 18 0
= 20807 1
= 18 25
= 1 2272
refl 2270
law 20811
subst 20810 2270 1 2276 20812
refl 8
law 20814
subst 20809 1 2270 20813 20815
add0 8
law 20817
subst 20808 8 20804 20816 20818
mp 20805 20806 20819
+ 1691 6
= 20821 1
s 19
s 20754
= 20824 1
s 20
s 20752
= 20827 1
+ 17 9
+ 127 19340
= 20830 128
refl 20829
law 20832
subst 20831 9 19327 19348 20833
= 1 20830
addS 17 8
law 20836
subst 20835 20829 20826 20837 20833
subst 20828 20829 20799 20834 20838
= 20824 208
refl 20823
law 20841
subst 20840 19 20 1984 20842
subst 20825 20826 20799 20839 20843
addS 18 1
law 20845
subst 20822 20823 20799 20844 20846
intro 20847
gen 20848
mp 20802 20820 20849
gen 20850
gen 20851
mp 24 20797 20852
intro 20853
= 19327 14862
imp 14 20855
all 20856
= 2270 2
ind 14
= 1 8220
refl 2
law 20861
subst 20860 2 1 6221 20862
subst 20261 1 2 20863 2276
mp 20858 20859 20864
s 13
= 1 14865
spec 11 1 1984
spec 10 5 20868
subst 20867 14862 20866 20869 14910
= 19340 208
refl 9
law 20872
subst 20871 8 13 1984 20873
subst 19341 20866 14862 20870 20874
subst 19553 9 14862 20875 19345
intro 20876
gen 20877
mp 20857 20865 20878
gen 20879
mp 16 20854 20880
intro 20881
+ 6 208
s 19327
= 20883 20884
imp 10 20885
all 20886
+ 208 0
= 20888 2271
ind 10
+ 6 0
= 20891 1
subst 19494 1 2270 20813 19516
add0 208
law 20894
subst 20892 208 2271 20893 20895
mp 20889 20890 20896
+ 183 6
= 20898 1
s 7
s 14868
= 20901 1
s 9
s 19340
= 20904 208
refl 20903
law 20906
subst 20905 9 19327 19348 20907
= 20901 208
refl 20900
law 20910
subst 20909 7 9 1984 20911
subst 20902 20903 20884 20908 20912
addS 6 1
law 20914
subst 20899 20900 20884 20913 20915
intro 20916
gen 20917
mp 20887 20897 20918
gen 20919
mp 12 20882 20920
intro 20921
+ 0 208
= 20923 208
imp 3 20924
all 20925
= 16969 0
ind 3
mp 20927 20928 16971
+ 0 6
= 20930 1
s 2
s 8220
= 20933 208
refl 20932
law 20935
subst 20934 2 1 1984 20936
addS 0 1
law 20938
subst 20931 20932 208 20937 20939
intro 20940
gen 20941
mp 20926 20929 20942
mp 4 20922 20943"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 5 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n0 * n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (n0 * n1)) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (n0 * n1)) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (n0 * n2)) + n5) = (Nat.succ ((Nat.succ (n0 * n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (n0 * n1)) * n4))) + (n0 * n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n0 * n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (n0 * n1))) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (n0 * n1))) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (n0 * n2)) + n5) = (Nat.succ ((Nat.succ (n0 * n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (n0 * n1)) * n4))) + (n0 * n2)))))))))))))) :=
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
