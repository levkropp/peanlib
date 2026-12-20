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
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n7
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n8
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 38
+ 102 2
v n5
s 104
* 105 4
s 106
= 103 107
imp 108 8
all 109
imp 110 8
* 2 107
+ 112 38
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 111 118
imp 119 8
imp 120 8
imp 101 121
imp 122 8
imp 123 8
imp 21 124
imp 125 8
imp 126 8
all 127
imp 128 8
imp 129 8
all 130
imp 131 8
* 49 24
= 23 133
imp 134 8
all 135
imp 136 8
v n9
* 138 49
= 48 139
imp 140 8
all 141
imp 142 8
imp 143 59
all 144
imp 145 79
imp 145 8
imp 147 93
imp 148 8
imp 146 149
imp 150 8
imp 47 151
imp 137 152
all 153
all 154
s 31
+ 156 2
v n6
* 158 104
s 159
* 160 4
s 161
= 157 162
imp 163 8
all 164
imp 165 8
* 2 162
+ 167 31
= 12 168
imp 169 8
all 170
imp 171 8
imp 172 8
imp 166 173
imp 174 8
imp 175 8
imp 155 176
imp 177 8
imp 178 8
imp 21 179
imp 180 8
imp 181 8
all 182
imp 183 8
imp 184 8
all 185
imp 186 8
* 12 2
= 188 4
imp 189 8
all 190
imp 191 8
imp 187 192
imp 132 193
all 194
all 195
all 196
all 197"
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
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
= 7 69
imp 549 89
all 550
imp 551 89
imp 207 552
imp 521 553
all 554
all 555
* 51 5
s 557
= 298 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 0
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
= 184 0
imp 572 89
all 573
imp 574 89
* 183 127
s 576
= 7 577
imp 578 89
all 579
imp 580 89
* 1 577
+ 582 5
= 142 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 581 588
imp 589 89
v n6
= 59 591
imp 592 89
all 593
imp 594 89
imp 510 259
imp 595 596
all 597
s 6
+ 599 1
s 183
* 601 127
s 602
= 600 603
imp 604 89
all 605
imp 606 89
* 1 603
+ 608 6
= 142 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
imp 598 616
imp 598 89
= 7 603
imp 619 89
all 620
imp 621 89
+ 608 5
= 142 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 622 628
imp 629 89
imp 618 630
imp 631 89
imp 617 632
imp 633 89
imp 590 634
imp 575 635
all 636
all 637
imp 571 89
imp 638 639
imp 640 89
imp 641 89
imp 571 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
= 298 6
imp 652 89
all 653
imp 654 89
all 655
= 298 69
imp 657 89
all 658
imp 659 89
imp 302 660
imp 443 661
all 662
all 663
= 330 69
imp 665 89
all 666
imp 667 89
imp 334 668
all 669
all 670
all 671
= 8 127
imp 673 89
all 674
imp 675 89
imp 676 258
imp 302 677
all 678
imp 136 89
imp 679 680
imp 681 89
imp 682 89
imp 302 683
imp 684 89
imp 685 89
all 686
imp 687 89
all 688
all 689
= 7 394
imp 691 89
all 692
imp 693 89
* 394 1
+ 695 5
= 696 17
imp 697 89
all 698
imp 699 89
imp 700 89
imp 694 701
imp 702 89
imp 703 89
all 704
imp 705 89
all 706
all 707
* 577 1
+ 709 5
= 710 142
imp 711 89
all 712
imp 713 89
imp 714 89
imp 581 715
imp 716 89
imp 717 590
all 718
all 719
all 720
all 721
imp 590 89
all 723
imp 724 89
all 725
all 726
all 727
imp 302 212
all 729
* 5 365
s 731
= 58 732
imp 733 89
all 734
imp 735 89
imp 302 736
all 737
* 127 17
* 739 59
* 163 70
= 740 741
all 742
all 743
all 744
all 745
= 298 142
imp 747 89
all 748
imp 749 89
= 8 142
imp 751 89
all 752
imp 753 89
v n5
= 59 755
imp 756 89
all 757
imp 758 89
imp 754 759
imp 302 760
all 761
= 25 127
imp 763 89
all 764
imp 765 89
* 183 755
s 767
* 768 5
* 394 755
s 770
* 771 1
s 772
= 769 773
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 317 780
imp 766 781
imp 762 782
imp 750 783
all 784
all 785
all 786
all 787
s 70
* 5 789
+ 790 1
* 17 791
s 792
s 69
* 794 789
= 793 795
all 796
all 797
all 798
imp 219 510
imp 302 800
all 801
= 7 127
imp 803 89
all 804
imp 805 89
* 6 142
s 807
* 808 1
* 394 142
s 810
* 811 17
s 812
= 809 813
imp 814 89
all 815
imp 816 89
imp 806 817
all 818
imp 819 89
all 820
imp 821 89
imp 802 822
imp 443 823
all 824
all 825
s 695
+ 739 5
* 827 828
+ 17 829
* 1 828
+ 831 17
* 832 394
+ 833 5
= 830 834
all 835
all 836
all 837
all 838
= 184 811
imp 840 89
all 841
imp 842 89
* 1 811
+ 844 17
= 755 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
* 811 1
= 853 5
imp 854 89
all 855
imp 856 89
+ 755 5
= 858 845
imp 859 89
all 860
imp 861 89
imp 862 89
imp 843 863
imp 864 89
imp 857 865
imp 852 866
all 867
all 868
all 869
all 870
all 871
= 298 127
imp 873 89
all 874
imp 875 89
= 59 142
imp 877 89
all 878
imp 879 89
imp 676 880
imp 302 881
all 882
= 5 845
imp 884 89
all 885
imp 886 89
imp 887 89
imp 843 888
imp 889 89
= 184 755
imp 891 89
all 892
imp 893 89
* 183 591
s 895
= 7 896
imp 897 89
all 898
imp 899 89
v n7
* 1 896
+ 902 5
= 901 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 900 908
imp 909 89
= 127 903
imp 911 89
all 912
imp 913 89
imp 914 89
imp 900 915
imp 916 89
imp 910 917
imp 894 918
all 919
all 920
imp 921 89
imp 890 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 676 927
imp 883 928
imp 876 929
all 930
all 931
all 932
all 933
imp 590 754
all 935
all 936
all 937
all 938
s 755
= 435 940
imp 941 89
all 942
imp 943 89
* 434 5
+ 945 127
= 946 755
* 434 1
+ 948 17
= 949 755
imp 950 219
imp 947 951
imp 944 952
all 953
all 954
all 955
all 956
all 957
all 958
= 184 394
imp 960 89
all 961
imp 962 89
+ 695 17
= 964 142
imp 965 89
all 966
imp 967 89
imp 968 89
imp 963 969
imp 970 89
= 696 142
imp 972 89
all 973
imp 974 89
imp 975 89
imp 694 976
imp 977 89
imp 978 119
imp 971 979
all 980
all 981
all 982
all 983
imp 590 717
all 985
all 986
all 987
all 988
= 7 811
imp 990 89
all 991
imp 992 89
+ 844 5
= 755 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 119
imp 852 1002
all 1003
all 1004
all 1005
all 1006
all 1007
= 143 5
imp 1009 89
all 1010
imp 1011 89
* 183 142
s 1013
= 7 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 5
= 127 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
imp 910 1027
imp 894 1028
all 1029
all 1030
imp 1031 89
all 1032
imp 1033 89
imp 1012 1034
imp 679 1035
imp 302 1036
all 1037
all 1038
all 1039
all 1040
s 945
= 480 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 127
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
= 184 591
imp 1056 89
all 1057
imp 1058 89
* 183 901
s 1060
= 7 1061
imp 1062 89
all 1063
imp 1064 89
v n8
* 1 1061
+ 1067 5
= 1066 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1065 1073
imp 1074 89
imp 1075 590
imp 1059 1076
all 1077
all 1078
imp 1079 89
imp 1055 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
all 1088
all 1089
all 1090
all 1091
* 183 1066
s 1093
= 7 1094
imp 1095 89
all 1096
imp 1097 89
v n9
* 1 1094
+ 1100 5
= 1099 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1098 1106
imp 1107 89
imp 1108 910
imp 894 1109
all 1110
all 1111
= 184 127
imp 1113 89
all 1114
imp 1115 89
= 755 1020
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1018 1121
imp 1122 89
imp 1123 910
imp 1116 1124
imp 1112 1125
all 1126
all 1127
all 1128
all 1129
all 1130
all 1131
all 1132
= 59 1066
imp 1134 89
all 1135
imp 1136 89
imp 1137 596
all 1138
imp 1139 616
imp 1139 89
imp 1141 630
imp 1142 89
imp 1140 1143
imp 1144 89
imp 590 1145
imp 1059 1146
all 1147
all 1148
imp 1055 89
imp 1149 1150
imp 1151 89
imp 1152 89
imp 571 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 880 596
all 1162
imp 1163 89
s 591
= 184 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 1146
all 1170
all 1171
s 434
* 1173 5
s 1174
= 480 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 127
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1172 1189
imp 1190 89
imp 1191 89
imp 571 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1164 1200
imp 1161 1201
all 1202
all 1203
all 1204
= 400 1175
imp 1206 89
all 1207
imp 1208 89
+ 1180 394
= 17 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1209 1215
imp 1216 89
imp 1217 89
imp 1172 1218
imp 1219 89
imp 1220 89
imp 571 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1163 1229
imp 1161 1230
all 1231
all 1232
all 1233
imp 1161 89
all 1235
imp 1236 89
all 1237
all 1238
= 59 901
imp 1240 89
all 1241
imp 1242 89
imp 1243 596
all 1244
imp 1245 616
imp 1245 89
imp 1247 630
imp 1248 89
imp 1246 1249
imp 1250 89
imp 590 1251
imp 575 1252
all 1253
all 1254
= 480 558
imp 1256 89
all 1257
imp 1258 89
+ 563 127
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 89
imp 1255 1268
imp 1269 89
imp 1270 89
imp 571 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 206
all 1280
all 1281
= 184 901
imp 1283 89
all 1284
imp 1285 89
= 59 1099
imp 1287 89
all 1288
imp 1289 89
imp 1290 596
all 1291
imp 1292 616
imp 1292 89
imp 1294 630
imp 1295 89
imp 1293 1296
imp 1297 89
imp 590 1298
imp 1286 1299
all 1300
all 1301
* 940 5
s 1303
= 480 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 127
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
imp 1317 89
imp 1302 1318
imp 1319 89
imp 1320 89
imp 571 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 880 259
imp 759 1330
all 1331
imp 1332 209
imp 1332 89
imp 1334 119
imp 1335 89
imp 1333 1336
imp 1337 89
imp 1338 89
imp 1329 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1200 1344
all 1345
all 1346
all 1347
= 435 1304
imp 1349 89
all 1350
imp 1351 89
+ 1309 142
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1302 1361
imp 1362 89
imp 1363 89
imp 571 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1329 119
imp 1372 1373
all 1374
all 1375
all 1376
all 1377
s 901
= 184 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 1299
all 1384
all 1385
s 940
* 1387 5
s 1388
= 480 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 127
= 17 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
imp 1402 89
imp 1386 1403
imp 1404 89
imp 1405 89
imp 571 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 1 6
imp 1332 1415
imp 1334 261
imp 1417 89
imp 1416 1418
imp 1419 89
imp 1414 1420
imp 1372 1421
all 1422
all 1423
all 1424
all 1425
imp 258 259
imp 510 1427
all 1428
imp 880 1427
all 1430
imp 1429 1431
imp 334 1432
all 1433
all 1434
all 1435
imp 258 596
all 1437
imp 1429 1438
all 1439
all 1440
imp 231 89
all 1442
imp 1443 89
imp 1444 206
all 1445
imp 258 258
imp 102 1447
all 1448
imp 1449 89
imp 92 1450
imp 1451 89
imp 1452 89
imp 102 1453
imp 1454 89
all 1455
+ 69 1
= 1457 127
imp 1458 89
imp 806 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 302 1467
all 1468
all 1469
= 17 0
= 1 127
imp 1471 1472
+ 330 5
= 1474 142
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 806 1479
imp 1480 89
imp 876 1481
imp 1482 89
imp 1473 1483
imp 1484 89
imp 1461 1485
all 1486
all 1487
all 1488
all 1489
imp 292 515
+ 70 5
= 1492 127
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 317 1497
imp 1498 89
imp 443 1499
imp 1500 89
imp 1491 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
all 1506
all 1507
imp 510 258
imp 880 1509
all 1510
imp 1511 89
imp 258 1512
imp 1513 89
imp 1514 89
imp 510 1515
imp 1516 89
imp 880 258
imp 510 1518
all 1519
imp 1520 89
imp 510 1521
imp 1522 89
imp 1523 89
imp 258 1524
imp 1525 89
imp 1517 1526
all 1527
all 1528
all 1529
= 330 18
imp 1531 89
all 1532
imp 1533 89
imp 1534 338
imp 334 1535
all 1536
all 1537
all 1538
imp 1534 334
imp 338 1540
all 1541
all 1542
all 1543
+ 17 163
+ 0 330
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 291
all 1554
all 1555
* 755 5
+ 142 1557
* 755 1
+ 127 1559
= 1558 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
+ 127 1557
+ 17 1559
= 1568 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 1558 1569
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1576 1583
imp 1567 1584
all 1585
all 1586
all 1587
all 1588
* 142 5
+ 127 1590
* 142 1
+ 17 1592
= 1591 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
+ 17 1590
+ 127 1592
= 1601 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1600 1609
all 1610
all 1611
all 1612
= 1592 127
imp 1614 89
all 1615
imp 1616 89
imp 1600 1576
imp 1617 1618
all 1619
all 1620
all 1621
all 1622
imp 291 1553
all 1624
all 1625
imp 759 258
imp 880 1627
all 1628
imp 1629 89
imp 880 1630
imp 1631 89
imp 1632 89
imp 510 1633
imp 1634 89
imp 510 1627
all 1636
imp 1637 89
imp 880 1638
imp 1639 89
imp 1640 89
imp 258 1641
imp 1642 89
imp 1635 1643
imp 1567 1644
all 1645
all 1646
all 1647
all 1648
imp 1471 292
= 7 142
imp 1651 89
all 1652
imp 1653 89
+ 739 1
= 1655 142
imp 1656 89
imp 1654 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 876 1662
imp 1663 89
imp 1650 1664
imp 1665 89
imp 1461 1666
all 1667
all 1668
all 1669
all 1670
imp 292 206
imp 443 1464
imp 1673 89
imp 1672 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
all 1679
all 1680
= 480 755
imp 1682 89
all 1683
imp 1684 89
* 142 127
+ 1686 17
= 1687 755
imp 1688 89
imp 1685 1689
imp 1690 89
= 7 755
imp 1692 89
all 1693
imp 1694 89
+ 1590 1
= 1696 755
imp 1697 89
imp 1695 1698
imp 1699 89
= 127 5
= 17 1
imp 1702 89
imp 1701 1703
imp 1704 89
imp 1700 1705
imp 1691 1706
all 1707
all 1708
all 1709
all 1710
all 1711
all 1712
imp 1485 1461
imp 1666 1714
imp 876 1715
all 1716
all 1717
all 1718
all 1719
imp 1485 1458
imp 1666 1721
all 1722
all 1723
all 1724
all 1725
+ 142 330
= 1545 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1503 1734
all 1735
all 1736
all 1737
= 127 0
= 5 17
imp 1739 1740
= 184 142
imp 1742 89
all 1743
imp 1744 89
+ 1592 17
= 1746 127
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1745 1751
imp 1752 89
imp 750 1753
imp 1754 89
imp 1741 1755
imp 1756 89
imp 759 1518
all 1758
imp 1759 89
imp 510 1760
imp 1761 89
imp 1762 89
imp 880 1763
imp 1764 89
imp 1643 1765
imp 1757 1766
all 1767
all 1768
all 1769
all 1770
imp 1517 89
all 1772
imp 1773 89
imp 766 1774
all 1775
all 1776
all 1777
all 1774
all 1779
* 739 1
= 1781 163
imp 1782 89
all 1783
imp 1784 89
imp 291 1785
all 1786
all 1787
all 1788
imp 1471 89
imp 1785 291
imp 1790 1791
all 1792
all 1793
all 1794
= 330 755
imp 1796 89
all 1797
imp 1798 89
= 330 142
imp 1800 89
all 1801
imp 1802 89
imp 759 880
imp 595 1804
all 1805
imp 1806 89
imp 1803 1807
imp 1808 89
imp 1809 89
imp 1799 1810
imp 1811 89
* 17 755
= 59 1813
imp 1814 89
all 1815
imp 1816 89
* 17 142
= 59 1818
imp 1819 89
all 1820
imp 1821 89
* 17 127
= 59 1823
imp 1824 89
all 1825
imp 1826 89
imp 1822 1827
imp 1817 1828
imp 1812 1829
all 1830
all 1831
all 1832
all 1833
all 1834
imp 119 291
all 1836
all 1837
= 55 17
imp 1839 89
all 1840
imp 1841 89
= 59 51
imp 1843 89
all 1844
imp 1845 89
imp 258 1846
imp 510 1847
all 1848
imp 1849 89
imp 97 1850
imp 1851 89
imp 1852 89
imp 1842 1853
imp 1854 89
imp 1429 1855
all 1856
all 1857
= 59 739
imp 1859 89
all 1860
imp 1861 89
imp 1862 510
imp 510 1862
imp 1864 89
imp 1863 1865
imp 1866 89
imp 1438 1867
all 1868
all 1869
all 1870
imp 258 1330
all 1872
imp 1862 258
imp 258 1862
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1873 1878
all 1879
all 1880
all 1881
= 59 1686
imp 1883 89
all 1884
imp 1885 89
imp 1886 1427
all 1887
imp 1429 89
imp 1431 1889
imp 1890 89
imp 1888 1891
imp 1891 1888
imp 1893 89
imp 1892 1894
imp 1895 89
all 1896
all 1897
all 1898
= 250 127
imp 1900 89
all 1901
imp 1902 89
imp 260 1472
imp 880 1904
all 1905
imp 1906 89
imp 1903 1907
imp 1908 89
imp 334 89
* 1099 901
= 184 1911
imp 1912 89
all 1913
imp 1914 89
v n10
* 1916 1099
= 59 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 596
all 1922
imp 1923 616
imp 1923 89
imp 1925 630
imp 1926 89
imp 1924 1927
imp 1928 89
imp 590 1929
imp 1915 1930
all 1931
all 1932
* 901 755
s 1934
* 1935 5
s 1936
= 435 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 142
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 89
imp 1933 1951
imp 1952 89
imp 1953 89
imp 571 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1915 1299
all 1963
all 1964
+ 142 127
s 1966
+ 1967 1
= 1968 1937
imp 1969 89
all 1970
imp 1971 89
+ 1942 1966
= 17 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 1980 89
imp 1965 1981
imp 1982 89
imp 1983 89
imp 571 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1329 1992
imp 1962 1993
all 1994
all 1995
s 1911
= 184 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 1930
all 2002
all 2003
s 1935
* 2005 5
s 2006
= 435 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 142
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
imp 2020 89
imp 2004 2021
imp 2022 89
imp 2023 89
imp 571 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2001 1299
all 2033
all 2034
= 1968 2007
imp 2036 89
all 2037
imp 2038 89
+ 2012 1966
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2039 2045
imp 2046 89
imp 2047 89
imp 2035 2048
imp 2049 89
imp 2050 89
imp 571 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 1414 2059
imp 2032 2060
all 2061
all 2062
imp 1996 2063
imp 1910 2064
imp 1909 2065
all 2066
all 2067
all 2068
imp 759 596
all 2070
= 184 1066
imp 2072 89
all 2073
imp 2074 89
v n11
* 2076 1916
= 59 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 596
all 2082
imp 2083 616
imp 2083 89
imp 2085 630
imp 2086 89
imp 2084 2087
imp 2088 89
imp 590 2089
imp 2075 2090
all 2091
all 2092
* 1165 5
s 2094
= 435 2095
imp 2096 89
all 2097
imp 2098 89
* 1 2095
+ 2100 142
= 17 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2099 2106
imp 2107 89
imp 2108 89
imp 2093 2109
imp 2110 89
imp 2111 89
imp 571 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
= 59 1916
imp 2121 89
all 2122
imp 2123 89
imp 2124 596
all 2125
imp 2126 616
imp 2126 89
imp 2128 630
imp 2129 89
imp 2127 2130
imp 2131 89
imp 590 2132
imp 1286 2133
all 2134
all 2135
imp 2136 1318
imp 2137 89
imp 2138 89
imp 571 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2075 2133
all 2148
all 2149
= 1968 2095
imp 2151 89
all 2152
imp 2153 89
+ 2100 1966
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 2150 2163
imp 2164 89
imp 2165 89
imp 571 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2147 2174
imp 2120 2175
all 2176
all 2177
s 1066
= 184 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 2090
all 2184
all 2185
s 1165
* 2187 5
s 2188
= 435 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 142
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 89
imp 2186 2203
imp 2204 89
imp 2205 89
imp 571 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2183 2133
all 2215
all 2216
= 1968 2189
imp 2218 89
all 2219
imp 2220 89
+ 2194 1966
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 2217 2230
imp 2231 89
imp 2232 89
imp 571 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2147 2241
imp 2214 2242
all 2243
all 2244
imp 2178 2245
imp 2071 2246
all 2247
all 2248
all 2249
all 2250
* 1916 1066
+ 2252 1379
= 184 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 2090
all 2258
all 2259
* 1066 591
+ 2261 940
s 2262
* 2263 5
s 2264
= 435 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 142
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 89
imp 2260 2279
imp 2280 89
imp 2281 89
imp 571 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 480 2189
imp 2291 89
all 2292
imp 2293 89
+ 2194 127
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
imp 2217 2303
imp 2304 89
imp 2305 89
imp 571 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2257 2133
all 2315
all 2316
= 1968 2265
imp 2318 89
all 2319
imp 2320 89
+ 2270 1966
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 89
imp 2317 2330
imp 2331 89
imp 2332 89
imp 571 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2314 2341
imp 2290 2342
all 2343
all 2344
imp 1654 2345
all 2346
imp 1996 2347
imp 1910 2348
imp 1909 2349
all 2350
all 2351
all 2352
imp 291 89
all 1996
imp 2354 2355
imp 521 2356
all 2357
all 2358
imp 338 1534
imp 334 2360
all 2361
all 2362
all 2363
+ 127 17
= 59 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 259
imp 510 2370
all 2371
imp 2372 1429
imp 1429 2372
imp 2374 89
imp 2373 2375
imp 2376 89
all 2377
all 2378
imp 1059 1252
all 2380
all 2381
imp 2382 1150
imp 2383 89
imp 2384 89
imp 571 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 1059 1299
all 2394
all 2395
imp 2396 1150
imp 2397 89
imp 2398 89
imp 571 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
+ 1066 591
= 184 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 1299
all 2413
all 2414
+ 755 127
s 2416
+ 2417 1
+ 591 142
s 2419
* 2420 5
s 2421
= 2418 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 2416
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2415 2436
imp 2437 89
imp 2438 89
imp 571 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2407 2447
all 2448
all 2449
imp 2393 2450
all 2451
all 2452
* 755 901
= 184 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 1146
all 2459
all 2460
* 127 142
s 2462
+ 2463 1
* 127 755
s 2465
* 2466 5
s 2467
= 2464 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 2462
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 89
imp 2461 2482
imp 2483 89
imp 2484 89
imp 571 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
all 2493
imp 2393 2494
all 2495
all 2496
= 250 142
imp 2498 89
all 2499
imp 2500 89
= 1 142
imp 260 2502
imp 759 2503
all 2504
imp 2505 89
imp 2501 2506
imp 2507 89
imp 1617 89
imp 1286 1146
all 2510
all 2511
imp 2512 1361
imp 2513 89
imp 2514 89
imp 571 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 1066 901
= 184 2524
imp 2525 89
all 2526
imp 2527 89
* 1099 1066
= 59 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 596
all 2534
imp 2535 616
imp 2535 89
imp 2537 630
imp 2538 89
imp 2536 2539
imp 2540 89
imp 590 2541
imp 2528 2542
all 2543
all 2544
* 591 755
s 2546
* 2547 5
s 2548
= 480 2549
imp 2550 89
all 2551
imp 2552 89
* 1 2549
+ 2554 127
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
imp 2562 89
imp 2545 2563
imp 2564 89
imp 2565 89
imp 571 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
= 13 163
imp 2574 2575
imp 2523 2576
imp 2509 2577
imp 2508 2578
all 2579
all 2580
all 2581
all 2582
= 208 127
= 2464 2549
imp 2585 89
all 2586
imp 2587 89
+ 2554 2462
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2545 2597
imp 2598 89
imp 2599 89
imp 571 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2584 2608
imp 2523 2609
imp 2509 2610
imp 2508 2611
all 2612
all 2613
all 2614
all 2615
imp 1059 2542
all 2617
all 2618
imp 2619 1150
imp 2620 89
imp 2621 89
imp 571 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 1161 2630
all 2631
all 2632
imp 291 2633
all 2634
all 2635
imp 102 596
all 2637
imp 2638 616
imp 2638 89
imp 2640 630
imp 2641 89
imp 2639 2642
imp 2643 89
imp 590 2644
imp 575 2645
all 2646
all 2647
imp 2648 1268
imp 2649 89
imp 2650 89
imp 571 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 206
all 2660
imp 2574 291
imp 2523 2662
all 2663
all 2664
all 2665
imp 317 2666
all 2667
all 2668
= 7 6
imp 2670 89
all 2671
imp 2672 89
= 7 183
imp 2674 89
all 2675
imp 2676 89
imp 2677 2666
hyp
spec 2668 208 2679
spec 2678 1 2680
spec 107 208 2679
mp 2673 2681 2682
gen 2683
intro 2684
all 2678
imp 2668 2686
all 2687
= 7 0
imp 2689 89
all 2690
imp 2691 89
imp 2692 2666
all 2693
ind 2668
spec 196 1 2679
imp 112 201
imp 575 2697
= 480 17
imp 2699 89
all 2700
imp 2701 89
= 480 5
imp 2703 89
all 2704
imp 2705 89
imp 123 2706
imp 2702 2707
all 2708
spec 140 208 2679
spec 2709 0 2710
spec 2698 1 2711
mp 2692 2712 2679
spec 112 1 2679
mp 112 2713 2714
mp 195 2696 2715
intro 2716
dne 2717
intro 2718
gen 2719
mp 2694 2695 2720
spec 547 1 2679
mp 260 2722 2679
= 59 2252
imp 2724 89
all 2725
imp 2726 89
imp 2727 596
all 2728
imp 2729 616
imp 2729 89
imp 2731 630
imp 2732 89
imp 2730 2733
imp 2734 89
imp 590 2735
imp 1915 2736
all 2737
all 2738
= 480 1937
imp 2740 89
all 2741
imp 2742 89
+ 1942 127
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2743 2749
imp 2750 89
imp 2751 89
imp 2739 2752
imp 2753 89
imp 2754 89
imp 571 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 291
imp 2523 2764
all 2765
all 2766
all 2767
* 1916 901
= 184 2769
imp 2770 89
all 2771
imp 2772 89
* 2076 1066
= 59 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 596
all 2779
imp 2780 616
imp 2780 89
imp 2782 630
imp 2783 89
imp 2781 2784
imp 2785 89
imp 590 2786
imp 2773 2787
all 2788
all 2789
* 1066 755
s 2791
* 2792 5
s 2793
= 480 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 127
= 17 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
imp 2807 89
imp 2790 2808
imp 2809 89
imp 2810 89
imp 571 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 291
imp 2523 2820
all 2821
all 2822
all 2823
= 184 2529
imp 2825 89
all 2826
imp 2827 89
imp 2828 1930
all 2829
all 2830
* 901 591
s 2832
* 2833 5
s 2834
= 480 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 127
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 2848 89
imp 2831 2849
imp 2850 89
imp 2851 89
imp 571 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 1059 2090
all 2863
all 2864
imp 2865 1150
imp 2866 89
imp 2867 89
imp 571 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
spec 1238 739 2679
spec 2879 739 2880
* 591 1
* 755 142
= 2882 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
= 591 208
imp 2889 89
all 2890
= 755 0
imp 2892 89
spec 213 755 2679
= 0 755
= 298 591
imp 2896 89
all 2897
imp 2898 89
= 0 1
imp 2900 89
imp 302 2901
spec 204 0 2679
spec 2902 755 2903
= 250 591
imp 2905 89
all 2906
imp 2907 89
= 298 249
imp 2909 89
all 2910
imp 2911 89
imp 254 302
imp 2912 2913
imp 123 302
imp 443 2915
all 2916
spec 140 51 2679
spec 2917 249 2918
spec 2914 755 2919
spec 117 51 2679
mp 2912 2920 2921
= 1 591
imp 260 2923
imp 1243 2924
all 2925
imp 2926 89
imp 2908 2927
mp 2908 2679 2679
intro 2929
intro 2930
mp 2928 2679 2931
intro 2932
dne 2933
mp 2908 2922 2934
mp 2899 2904 2935
refl 755
law 2937
subst 2923 755 0 2679 2938
mp 2895 2936 2939
intro 2940
mp 2893 2894 2941
= 1559 5
imp 2943 89
all 2944
imp 2945 89
* 2076 1917
= 184 2947
imp 2948 89
all 2949
imp 2950 89
v n12
* 2952 2077
= 59 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 596
all 2958
imp 2959 616
imp 2959 89
imp 2961 630
imp 2962 89
imp 2960 2963
imp 2964 89
imp 590 2965
imp 2951 2966
all 2967
all 2968
+ 940 1
* 1099 2524
s 2971
* 2972 5
s 2973
= 2970 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 755
= 17 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
imp 2987 89
imp 2969 2988
imp 2989 89
imp 2990 89
imp 571 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
= 2464 2974
imp 3000 89
all 3001
imp 3002 89
+ 2979 2462
= 17 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3003 3009
imp 3010 89
imp 3011 89
imp 2969 3012
imp 3013 89
imp 3014 89
imp 571 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
= 184 2953
imp 3024 89
all 3025
imp 3026 89
v n13
* 2952 2076
* 3028 3029
= 59 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 596
all 3035
imp 3036 616
imp 3036 89
imp 3038 630
imp 3039 89
imp 3037 3040
imp 3041 89
imp 590 3042
imp 3027 3043
all 3044
all 3045
* 142 755
s 3047
+ 3048 1
* 1916 2529
s 3050
* 3051 5
s 3052
= 3049 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 3047
= 17 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
imp 3066 89
imp 3046 3067
imp 3068 89
imp 3069 89
imp 571 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
= 480 3053
imp 3079 89
all 3080
imp 3081 89
+ 3058 127
= 17 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3089 89
imp 3090 89
imp 3046 3091
imp 3092 89
imp 3093 89
imp 571 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
* 5 17
= 3103 1
imp 3102 3104
imp 3078 3105
= 184 3030
imp 3107 89
all 3108
imp 3109 89
v n14
* 3028 2952
* 3111 3112
= 59 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 596
all 3118
imp 3119 616
imp 3119 89
imp 3121 630
imp 3122 89
imp 3120 3123
imp 3124 89
imp 590 3125
imp 3110 3126
all 3127
all 3128
s 2947
* 3130 5
s 3131
= 435 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 142
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
imp 3145 89
imp 3129 3146
imp 3147 89
imp 3148 89
imp 571 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
= 480 3132
imp 3158 89
all 3159
imp 3160 89
+ 3137 127
= 17 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3161 3167
imp 3168 89
imp 3169 89
imp 3129 3170
imp 3171 89
imp 3172 89
imp 571 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 119
imp 3157 3182
all 3183
v n15
* 3111 3028
* 3185 3186
= 59 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 596
all 3192
imp 3193 616
imp 3193 89
imp 3195 630
imp 3196 89
imp 3194 3197
imp 3198 89
imp 590 3199
imp 1286 3200
all 3201
all 3202
imp 3203 1361
imp 3204 89
imp 3205 89
imp 571 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3203 1318
imp 3215 89
imp 3216 89
imp 571 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 119
imp 3214 3226
all 3227
all 3228
* 591 2883
spec 1377 3230 2679
spec 3229 3230 3231
spec 3184 64 3232
spec 3106 17 3233
= 208 591
= 184 1917
imp 3236 89
all 3237
imp 3238 89
imp 3239 2090
all 3240
all 3241
s 2524
* 3243 5
s 3244
= 435 3245
imp 3246 89
all 3247
imp 3248 89
* 1 3245
+ 3250 142
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 89
imp 3242 3259
imp 3260 89
imp 3261 89
imp 571 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
* 901 1
= 3271 2546
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
= 250 901
imp 3277 89
all 3278
imp 3279 89
= 1 901
imp 260 3281
imp 1137 3282
all 3283
imp 3284 89
imp 3280 3285
imp 3286 89
= 250 1066
imp 3288 89
all 3289
imp 3290 89
= 1 1066
imp 260 3292
imp 1290 3293
all 3294
imp 3295 89
imp 3291 3296
imp 3297 89
* 1066 1
= 3299 2832
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
= 184 2077
imp 3305 89
all 3306
imp 3307 89
= 59 3029
imp 3309 89
all 3310
imp 3311 89
imp 3312 596
all 3313
imp 3314 616
imp 3314 89
imp 3316 630
imp 3317 89
imp 3315 3318
imp 3319 89
imp 590 3320
imp 3308 3321
all 3322
all 3323
s 2529
* 3325 5
s 3326
= 2970 3327
imp 3328 89
all 3329
imp 3330 89
* 1 3327
+ 3332 755
= 17 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3331 3338
imp 3339 89
imp 3340 89
imp 3324 3341
imp 3342 89
imp 3343 89
imp 571 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
= 208 901
+ 2466 1
= 3354 3053
imp 3355 89
all 3356
imp 3357 89
+ 3058 2465
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3358 3364
imp 3365 89
imp 3366 89
imp 3046 3367
imp 3368 89
imp 3369 89
imp 571 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3353 3378
imp 3352 3379
imp 3304 3380
imp 3298 3381
= 250 1099
imp 3383 89
all 3384
imp 3385 89
= 1 1099
imp 260 3387
imp 2124 3388
all 3389
imp 3390 89
imp 3386 3391
imp 3392 89
* 1099 1
= 3394 2524
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
= 184 3029
imp 3400 89
all 3401
imp 3402 89
= 59 3112
imp 3404 89
all 3405
imp 3406 89
imp 3407 596
all 3408
imp 3409 616
imp 3409 89
imp 3411 630
imp 3412 89
imp 3410 3413
imp 3414 89
imp 590 3415
imp 3403 3416
all 3417
all 3418
s 1917
* 3420 5
s 3421
= 435 3422
imp 3423 89
all 3424
imp 3425 89
* 1 3422
+ 3427 142
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3426 3433
imp 3434 89
imp 3435 89
imp 3419 3436
imp 3437 89
imp 3438 89
imp 571 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
= 208 1066
= 2464 3132
imp 3449 89
all 3450
imp 3451 89
+ 3137 2462
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3452 3458
imp 3459 89
imp 3460 89
imp 3129 3461
imp 3462 89
imp 3463 89
imp 571 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3448 3472
imp 3447 3473
imp 3399 3474
imp 3393 3475
all 3476
= 250 1916
imp 3478 89
all 3479
imp 3480 89
= 59 2076
imp 3482 89
all 3483
imp 3484 89
= 1 1916
imp 260 3486
imp 3485 3487
all 3488
imp 3489 89
imp 3481 3490
imp 3491 89
* 1916 1
= 3493 127
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
= 208 1099
* 3111 901
= 184 3500
imp 3501 89
all 3502
imp 3503 89
* 3185 1066
= 59 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 596
all 3510
imp 3511 616
imp 3511 89
imp 3513 630
imp 3514 89
imp 3512 3515
imp 3516 89
imp 590 3517
imp 3504 3518
all 3519
all 3520
* 2952 755
s 3522
* 3523 5
s 3524
= 2464 3525
imp 3526 89
all 3527
imp 3528 89
* 1 3525
+ 3530 2462
= 17 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3529 3536
imp 3537 89
imp 3538 89
imp 3521 3539
imp 3540 89
imp 3541 89
imp 571 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3499 3550
imp 2523 3551
imp 3498 3552
imp 3492 3553
all 3554
all 3555
spec 2615 591 2679
spec 3556 2883 3557
spec 3477 5 3558
spec 3382 1 3559
mp 3287 3560 2679
mp 3276 3561 2679
mp 3270 3562 2679
refl 591
law 3564
subst 3281 591 208 2679 3565
mp 3235 3563 3566
mp 3023 3234 3567
imp 894 635
all 3569
all 3570
+ 1165 1
* 394 5
s 3573
= 3572 3574
imp 3575 89
all 3576
imp 3577 89
* 1 3574
+ 3579 591
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3578 3585
imp 3586 89
imp 3587 89
imp 3571 3588
imp 3589 89
imp 3590 89
imp 571 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
* 2546 142
* 2832 755
= 3601 1
* 755 591
* 142 3603
* 901 2546
= 1 3605
= 3605 1
* 591 3047
* 901 3603
= 3609 1
* 142 2546
* 755 2832
= 3612 1559
* 1 901
= 3271 3614
spec 66 591 2679
spec 3615 755 3616
refl 3611
law 3618
subst 3613 2546 3603 3617 3619
* 142 591
* 3621 755
* 2454 1
* 755 3271
= 3623 3624
* 591 5
* 3626 1
* 591 59
= 3627 3628
all 3629
spec 86 142 2679
spec 3630 591 3631
spec 3625 755 3632
* 591 142
* 3634 755
* 1934 591
* 1 591
= 3636 3637
spec 3615 142 3616
refl 3635
law 3640
subst 3638 3634 3621 3639 3641
= 1 3636
* 1934 1
* 901 1559
= 3644 3645
* 1066 5
* 3647 1
* 1066 59
= 3648 3649
all 3650
spec 86 591 2679
spec 3651 142 3652
spec 3646 755 3653
subst 3643 3635 3608 3654 3641
subst 3610 3635 3622 3642 3655
subst 3610 3622 3611 3633 3656
subst 3610 3611 3604 3620 3657
= 3605 3271
= 2882 3637
spec 66 755 2679
spec 3660 142 3661
refl 3230
law 3663
subst 3659 2883 3047 3662 3664
subst 3607 3608 3604 3658 3665
subst 3606 3230 3604 3666 3664
* 3603 142
* 591 901
* 3669 755
= 3670 1
* 755 3621
* 591 2454
= 3673 1
* 3047 591
* 3603 1
* 755 2882
= 3676 3677
spec 3630 755 3631
spec 3678 591 3679
* 2883 591
* 2546 901
= 3682 3614
refl 3681
law 3684
subst 3683 2883 3047 3662 3685
= 1 3682
* 2546 1
* 591 1559
= 3688 3689
* 901 5
* 3691 1
* 901 59
= 3692 3693
all 3694
spec 86 755 2679
spec 3695 142 3696
spec 3690 591 3697
subst 3687 3681 3672 3698 3685
subst 3674 3681 3675 3686 3699
subst 3674 3675 3604 3680 3700
* 755 3634
* 591 1934
= 3703 2882
refl 3702
law 3705
subst 3704 3634 3621 3639 3706
* 3669 1
* 591 3271
= 3708 3709
spec 3695 591 3696
spec 3710 142 3711
subst 3671 3702 3672 3707 3712
subst 3671 3672 3604 3701 3713
* 1 755
= 3601 3715
refl 3600
law 3717
subst 3716 2546 3603 3617 3718
subst 3602 3668 3604 3714 3719
subst 3602 3604 3230 3667 3720
subst 3599 3600 3230 3721 2679
mp 2999 3568 3722
* 1 17
= 70 3724
spec 66 5 2679
spec 3725 1 3726
= 1592 17
imp 3728 89
all 3729
imp 3730 89
= 1559 127
imp 3732 89
all 3733
imp 3734 89
= 1559 163
imp 3736 89
all 3737
imp 3738 89
imp 3735 3739
= 2882 17
imp 3741 89
all 3742
imp 3743 89
= 2882 69
imp 3745 89
all 3746
imp 3747 89
imp 3744 3748
all 3749
spec 671 127 2679
spec 3750 5 3751
spec 3740 1 3752
= 184 1099
imp 3754 89
all 3755
imp 3756 89
imp 3757 2133
all 3758
all 3759
* 1379 5
s 3761
= 3572 3762
imp 3763 89
all 3764
imp 3765 89
* 1 3762
+ 3767 591
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3766 3773
imp 3774 89
imp 3775 89
imp 3760 3776
imp 3777 89
imp 3778 89
imp 571 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
= 184 1916
imp 3788 89
all 3789
imp 3790 89
imp 3485 596
all 3792
imp 3793 616
imp 3793 89
imp 3795 630
imp 3796 89
imp 3794 3797
imp 3798 89
imp 590 3799
imp 3791 3800
all 3801
all 3802
+ 1379 1
* 2179 5
s 3805
= 3804 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 901
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3819 89
imp 3803 3820
imp 3821 89
imp 3822 89
imp 571 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
= 480 3327
imp 3832 89
all 3833
imp 3834 89
+ 3332 127
= 17 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
imp 3843 89
imp 3324 3844
imp 3845 89
imp 3846 89
imp 571 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 2946
imp 3831 3856
= 184 2076
imp 3858 89
all 3859
imp 3860 89
= 59 2952
imp 3862 89
all 3863
imp 3864 89
imp 3865 596
all 3866
imp 3867 616
imp 3867 89
imp 3869 630
imp 3870 89
imp 3868 3871
imp 3872 89
imp 590 3873
imp 3861 3874
all 3875
all 3876
s 1099
* 3878 5
s 3879
= 435 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 142
= 17 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
imp 3893 89
imp 3877 3894
imp 3895 89
imp 3896 89
imp 571 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
= 480 3422
imp 3906 89
all 3907
imp 3908 89
+ 3427 127
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3909 3915
imp 3916 89
imp 3917 89
imp 3419 3918
imp 3919 89
imp 3920 89
imp 571 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 291
imp 3905 3930
all 3931
* 3028 901
= 184 3933
imp 3934 89
all 3935
imp 3936 89
* 3111 1066
= 59 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 596
all 3943
imp 3944 616
imp 3944 89
imp 3946 630
imp 3947 89
imp 3945 3948
imp 3949 89
imp 590 3950
imp 3937 3951
all 3952
all 3953
* 2076 755
s 3955
* 3956 5
s 3957
= 480 3958
imp 3959 89
all 3960
imp 3961 89
* 1 3958
+ 3963 127
= 17 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3962 3969
imp 3970 89
imp 3971 89
imp 3954 3972
imp 3973 89
imp 3974 89
imp 571 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 291
imp 2523 3984
all 3985
all 3986
spec 3987 142 2679
spec 3932 127 3988
spec 3857 5 3989
mp 3787 3990 2679
mp 3270 3991 2679
mp 3731 3753 3992
subst 2946 59 64 3727 3993
subst 2946 64 17 3723 3994
mp 1617 2679 3995
intro 3996
gen 3997
mp 2891 2942 3998
intro 3999
dne 4000
mp 334 2679 4001
intro 4002
= 1592 5
imp 4004 89
all 4005
imp 4006 89
= 184 3050
imp 4008 89
all 4009
imp 4010 89
= 59 2947
imp 4012 89
all 4013
imp 4014 89
imp 4015 596
all 4016
imp 4017 616
imp 4017 89
imp 4019 630
imp 4020 89
imp 4018 4021
imp 4022 89
imp 590 4023
imp 4011 4024
all 4025
all 4026
* 1066 2832
s 4028
* 4029 5
s 4030
= 435 4031
imp 4032 89
all 4033
imp 4034 89
* 1 4031
+ 4036 142
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4035 4042
imp 4043 89
imp 4044 89
imp 4027 4045
imp 4046 89
imp 4047 89
imp 571 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
* 1066 127
s 4057
+ 4058 1
= 4059 4031
imp 4060 89
all 4061
imp 4062 89
+ 4036 4057
= 17 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4063 4069
imp 4070 89
imp 4071 89
imp 4027 4072
imp 4073 89
imp 4074 89
imp 571 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
* 1099 142
s 4084
+ 4085 1
= 4086 2974
imp 4087 89
all 4088
imp 4089 89
+ 2979 4084
= 17 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 89
imp 2969 4099
imp 4100 89
imp 4101 89
imp 571 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
= 480 2974
imp 4111 89
all 4112
imp 4113 89
+ 2979 127
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4114 4120
imp 4121 89
imp 4122 89
imp 2969 4123
imp 4124 89
imp 4125 89
imp 571 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
= 3626 1
imp 4134 4135
imp 4110 4136
= 435 3053
imp 4138 89
all 4139
imp 4140 89
+ 3058 142
= 17 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4141 4147
imp 4148 89
imp 4149 89
imp 3046 4150
imp 4151 89
imp 4152 89
imp 571 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 3102 119
imp 4161 4162
all 4163
imp 1286 3126
all 4165
all 4166
imp 4167 1361
imp 4168 89
imp 4169 89
imp 571 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4167 1318
imp 4179 89
imp 4180 89
imp 571 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 119
imp 4178 4190
all 4191
all 4192
* 755 1686
spec 1377 4194 2679
spec 4193 4194 4195
spec 4164 1559 4196
spec 4137 5 4197
imp 4011 1930
all 4199
all 4200
imp 4201 4072
imp 4202 89
imp 4203 89
imp 571 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 2951 2090
all 4213
all 4214
imp 4215 4123
imp 4216 89
imp 4217 89
imp 571 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 4134
imp 1059 3321
all 4228
all 4229
imp 4230 1150
imp 4231 89
imp 4232 89
imp 571 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 1059 3043
all 4242
all 4243
imp 4244 1150
imp 4245 89
imp 4246 89
imp 571 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4241 4255
all 4256
= 3271 5
imp 4258 89
all 4259
imp 4260 89
imp 1059 3951
all 4262
all 4263
imp 4264 1150
imp 4265 89
imp 4266 89
imp 571 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 1161 4275
all 4276
all 4277
imp 4261 4278
spec 2635 755 2679
spec 4279 1686 4280
mp 2887 4281 2679
spec 4257 4194 4282
spec 4227 1559 4283
* 755 1917
= 184 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 2090
all 4290
all 4291
* 127 2524
s 4293
* 4294 5
s 4295
= 2464 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 2462
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
imp 4292 4310
imp 4311 89
imp 4312 89
imp 571 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
= 480 3245
imp 4322 89
all 4323
imp 4324 89
+ 3250 127
= 17 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4325 4331
imp 4332 89
imp 4333 89
imp 3242 4334
imp 4335 89
imp 4336 89
imp 571 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
* 755 2077
= 184 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 3321
all 4351
all 4352
* 127 2529
s 4354
* 4355 5
s 4356
= 2464 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 2462
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4353 4371
imp 4372 89
imp 4373 89
imp 571 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
all 4382
imp 4345 4383
spec 2496 1686 2679
spec 4384 1 4385
mp 2860 4386 2679
spec 4321 755 4387
mp 4212 4284 4388
mp 4083 4198 4389
= 2970 3574
imp 4391 89
all 4392
imp 4393 89
+ 3579 755
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 89
imp 3571 4403
imp 4404 89
imp 4405 89
imp 571 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
* 2883 127
= 3600 1
* 127 3047
= 1 3230
= 3230 1
* 755 2462
= 3608 1
* 127 2883
= 3611 1592
refl 4422
law 4424
subst 4423 2883 3047 3662 4425
* 2465 142
* 3621 1
* 142 2882
= 4428 4429
* 1557 1
* 755 59
= 4431 4432
all 4433
spec 86 127 2679
spec 4434 755 4435
spec 4430 142 4436
* 755 127
* 4438 142
= 3635 3715
spec 3660 127 3661
refl 4439
law 4442
subst 4440 4438 2465 4441 4443
= 1 3635
* 3634 1
* 591 1592
= 4446 4447
spec 3695 127 3696
spec 4448 142 4449
subst 4445 4439 4420 4450 4443
subst 4421 4439 4427 4444 4451
subst 4421 4427 4422 4437 4452
subst 4421 4422 4417 4426 4453
= 3230 2882
= 1559 3715
spec 66 142 2679
spec 4456 127 4457
refl 4194
law 4459
subst 4455 1686 2462 4458 4460
subst 4419 4420 4417 4454 4461
subst 4418 4194 4417 4462 4460
* 3047 127
= 3668 1
* 142 2465
= 3672 1
* 2462 755
* 3047 1
* 142 1559
= 4469 4470
spec 4434 142 4435
spec 4471 755 4472
* 1686 755
= 3681 3637
refl 4474
law 4476
subst 4475 1686 2462 4458 4477
= 1 3681
* 2883 1
* 755 1592
= 4480 4481
spec 3630 127 3631
spec 4482 755 4483
subst 4479 4474 4466 4484 4477
subst 4467 4474 4468 4478 4485
subst 4467 4468 4417 4473 4486
* 142 4438
= 3702 1559
refl 4488
law 4490
subst 4489 4438 2465 4441 4491
spec 3678 127 3679
subst 4465 4488 4466 4492 4493
subst 4465 4466 4417 4487 4494
* 1 142
= 3600 4496
refl 4415
law 4498
subst 4497 2883 3047 3662 4499
subst 4416 4464 4417 4495 4500
subst 4416 4417 4194 4463 4501
subst 4414 4415 4194 4502 2679
mp 4056 4390 4503
= 1 3626
spec 3660 1 3661
refl 1559
law 4507
subst 4505 1559 3715 4506 4508
= 1592 69
imp 4510 89
all 4511
imp 4512 89
imp 3731 4513
= 1559 17
imp 4515 89
all 4516
imp 4517 89
= 1559 69
imp 4519 89
all 4520
imp 4521 89
imp 4518 4522
all 4523
spec 671 17 2679
spec 4524 1 4525
spec 4514 755 4526
imp 2075 1299
all 4528
all 4529
= 2970 2095
imp 4531 89
all 4532
imp 4533 89
+ 2100 755
= 17 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4534 4540
imp 4541 89
imp 4542 89
imp 4530 4543
imp 4544 89
imp 4545 89
imp 571 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4345 4007
imp 3787 4555
= 435 3806
imp 4557 89
all 4558
imp 4559 89
+ 3811 142
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
imp 4568 89
imp 3803 4569
imp 4570 89
imp 4571 89
imp 571 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 3855 291
imp 4580 4581
all 4582
* 2952 901
= 184 4584
imp 4585 89
all 4586
imp 4587 89
* 3028 1066
= 59 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 596
all 4594
imp 4595 616
imp 4595 89
imp 4597 630
imp 4598 89
imp 4596 4599
imp 4600 89
imp 590 4601
imp 4588 4602
all 4603
all 4604
* 1916 755
s 4606
* 4607 5
s 4608
= 480 4609
imp 4610 89
all 4611
imp 4612 89
* 1 4609
+ 4614 127
= 17 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4613 4620
imp 4621 89
imp 4622 89
imp 4605 4623
imp 4624 89
imp 4625 89
imp 571 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 291
imp 2523 4635
all 4636
all 4637
spec 4638 127 2679
spec 4583 17 4639
spec 4556 1 4640
mp 4554 4641 2679
mp 2860 4642 2679
mp 338 4527 4643
subst 4007 3715 1559 4509 4644
subst 4007 1559 5 4504 4645
mp 334 2679 4646
intro 4647
mp 2888 4003 4648
intro 4649
dne 4650
mp 334 2679 4651
intro 4652
gen 4653
mp 2862 2881 4654
intro 4655
dne 4656
intro 4657
intro 4658
gen 4659
gen 4660
gen 4661
subst 2666 59 17 2679 4662
intro 4663
imp 1654 2666
spec 4665 1 2679
= 7 163
imp 4667 89
all 4668
imp 4669 89
imp 207 4670
imp 1909 4671
spec 555 5 2679
spec 4672 1 4673
mp 521 4674 2679
mp 207 4675 2679
subst 201 59 17 2679 4676
mp 806 4666 4677
mp 2666 4664 4678
intro 4679
spec 296 1 2679
spec 295 17 4681
= 64 17
spec 508 5 2679
= 1 69
refl 59
law 4686
subst 4685 59 64 3727 4687
subst 3104 59 17 2679 4688
mp 4683 4684 4689
intro 4690
mp 510 4682 4691
mp 1790 4692 2679
mp 207 4680 4693
mp 2824 2679 4694
intro 4695
gen 4696
mp 257 2679 4697
intro 4698
dne 4699
intro 4700
mp 258 2679 2679
intro 4702
intro 4703
mp 542 2679 4704
intro 4705
dne 4706
mp 258 4701 4707
intro 4708
mp 267 2679 2679
intro 4710
intro 4711
mp 542 2679 4712
intro 4713
dne 4714
mp 267 4709 4715
intro 4716
mp 543 4717 2679
mp 2768 2679 4718
intro 4719
gen 4720
mp 545 2723 4721
intro 4722
dne 4723
mp 2666 2679 4724
intro 4725
refl 1
law 4727
subst 261 1 51 2679 4728
imp 2512 1318
imp 4730 89
imp 4731 89
imp 571 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
= 480 2095
imp 4741 89
all 4742
imp 4743 89
+ 2100 127
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
imp 4752 89
imp 4530 4753
imp 4754 89
imp 4755 89
imp 571 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 1702
imp 4554 4765
= 435 3762
imp 4767 89
all 4768
imp 4769 89
+ 3767 142
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4770 4776
imp 4777 89
imp 4778 89
imp 3760 4779
imp 4780 89
imp 4781 89
imp 571 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
= 480 3762
imp 4791 89
all 4792
imp 4793 89
+ 3767 127
= 17 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4794 4800
imp 4801 89
imp 4802 89
imp 3760 4803
imp 4804 89
imp 4805 89
imp 571 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 119
imp 4790 4815
all 4816
imp 1286 3800
all 4818
all 4819
imp 4820 1361
imp 4821 89
imp 4822 89
imp 571 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4820 1318
imp 4832 89
imp 4833 89
imp 571 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 119
imp 4831 4843
all 4844
all 4845
spec 1377 17 2679
spec 4846 17 4847
spec 4817 5 4848
spec 4766 1 4849
mp 2523 4850 2679
= 435 3574
imp 4852 89
all 4853
imp 4854 89
+ 3579 142
= 17 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4855 4861
imp 4862 89
imp 4863 89
imp 3571 4864
imp 4865 89
imp 4866 89
imp 571 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
* 51 17
spec 56 17 2679
subst 4875 4876 17 4877 2679
mp 4740 4851 4878
spec 92 5 2679
subst 338 5 1 4879 4880
intro 4881
intro 4882
gen 4883
gen 4884
gen 4885
subst 2666 51 1 4729 4886
mp 2666 2679 4887
intro 4888
mp 260 4726 4889
intro 4890
dne 4891
mp 2666 2679 4892
intro 4893
subst 261 1 0 2679 4728
spec 2660 1 2679
* 0 17
spec 49 17 2679
subst 4875 4897 0 4898 2679
mp 2659 4896 4899
subst 261 1 0 4900 4728
spec 102 5 2679
subst 338 0 1 4901 4902
intro 4903
intro 4904
gen 4905
gen 4906
gen 4907
subst 2666 0 1 4895 4908
mp 2666 2679 4909
intro 4910
mp 207 4894 4911
intro 4912
dne 4913
intro 4914
imp 136 201
imp 1116 4916
spec 2709 5 2710
spec 4917 17 4918
mp 317 4919 2679
= 480 6
imp 4921 89
all 4922
imp 4923 89
imp 4924 136
spec 247 5 2679
spec 4925 17 4926
mp 963 4927 2679
mp 766 4920 4928
mp 806 4666 4929
intro 4930
gen 4931
mp 2668 4915 4932
intro 4933
gen 4934
intro 4935
gen 4936
mp 2688 2721 4937
mp 2669 2685 4938
intro 4939
imp 2648 639
imp 4941 89
imp 4942 89
imp 571 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
= 435 558
imp 4952 89
all 4953
imp 4954 89
+ 563 142
= 17 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4955 4961
imp 4962 89
imp 4963 89
imp 2648 4964
imp 4965 89
imp 4966 89
imp 571 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 2659 119
imp 4975 4976
all 4977
imp 1286 2645
all 4979
all 4980
imp 4981 1361
imp 4982 89
imp 4983 89
imp 571 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4981 1318
imp 4993 89
imp 4994 89
imp 571 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 119
imp 4992 5004
all 5005
all 5006
spec 1377 0 2679
spec 5007 0 5008
spec 4978 1 5009
spec 4977 0 5010
mp 2659 5011 2679
spec 650 0 2679
mp 4951 5012 5013
intro 5014
gen 5015
mp 2661 4940 5016
intro 5017
imp 1169 2542
all 5019
all 5020
imp 5021 1189
imp 5022 89
imp 5023 89
imp 571 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 1200 5032
all 5033
imp 2632 5034
all 5035
= 59 2524
imp 5037 89
all 5038
imp 5039 89
imp 5040 596
all 5041
imp 5042 616
imp 5042 89
imp 5044 630
imp 5045 89
imp 5043 5046
imp 5047 89
imp 590 5048
imp 575 5049
all 5050
all 5051
imp 5052 1268
imp 5053 89
imp 5054 89
imp 571 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 1279 5063
all 5064
ind 2632
imp 575 2542
all 5067
all 5068
imp 5069 1268
imp 5070 89
imp 5071 89
imp 571 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 1255 639
imp 5081 89
imp 5082 89
imp 571 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 575 1146
all 5092
all 5093
imp 5094 639
imp 5095 89
imp 5096 89
imp 571 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5094 1268
imp 5106 89
imp 5107 89
imp 571 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 2900
imp 5105 5117
imp 575 1299
all 5119
all 5120
imp 5121 4964
imp 5122 89
imp 5123 89
imp 571 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5121 1268
imp 5133 89
imp 5134 89
imp 571 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 119
imp 5132 5144
all 5145
imp 2136 1361
imp 5147 89
imp 5148 89
imp 571 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 2147 119
imp 5157 5158
all 5159
all 5160
spec 1377 5 2679
spec 5161 0 5162
spec 5146 0 5163
spec 5118 1 5164
spec 650 5 2679
mp 5091 5165 5166
mp 1279 5167 2679
spec 650 69 2679
subst 5080 0 1 5168 5169
intro 5170
gen 5171
mp 5065 5066 5172
imp 1329 89
all 5174
imp 1059 2133
all 5176
all 5177
imp 5178 1150
imp 5179 89
imp 5180 89
imp 571 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
spec 1238 17 2679
spec 5192 5 5193
imp 1383 1930
all 5195
all 5196
= 435 1389
imp 5198 89
all 5199
imp 5200 89
+ 1394 142
= 17 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5201 5207
imp 5208 89
imp 5209 89
imp 5197 5210
imp 5211 89
imp 5212 89
imp 571 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 1286 1930
all 5222
all 5223
imp 5224 1318
imp 5225 89
imp 5226 89
imp 571 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 2186 2303
imp 5236 89
imp 5237 89
imp 571 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 1386 5210
imp 5247 89
imp 5248 89
imp 571 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 2150 2109
imp 5258 89
imp 5259 89
imp 571 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 759 259
imp 595 5269
all 5270
imp 5271 1415
imp 5271 89
imp 5273 261
imp 5274 89
imp 5272 5275
imp 5276 89
imp 2314 5277
imp 5268 5278
imp 3757 3800
all 5280
all 5281
imp 5282 4779
imp 5283 89
imp 5284 89
imp 571 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
= 184 3878
imp 5294 89
all 5295
imp 5296 89
imp 5297 3800
all 5298
all 5299
s 1379
* 5301 5
s 5302
= 480 5303
imp 5304 89
all 5305
imp 5306 89
* 1 5303
+ 5308 127
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5307 5314
imp 5315 89
imp 5316 89
imp 5300 5317
imp 5318 89
imp 5319 89
imp 571 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 595 259
imp 1243 5329
all 5330
imp 5331 1415
imp 5331 89
imp 5333 261
imp 5334 89
imp 5332 5335
imp 5336 89
imp 5328 5337
imp 5293 5338
all 5339
imp 1286 3874
all 5341
all 5342
imp 5343 1361
imp 5344 89
imp 5345 89
imp 571 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 1383 3874
all 5355
all 5356
imp 5357 1403
imp 5358 89
imp 5359 89
imp 571 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 1137 1330
all 5369
imp 5370 1415
imp 5370 89
imp 5372 261
imp 5373 89
imp 5371 5374
imp 5375 89
imp 5368 5376
imp 5354 5377
all 5378
all 5379
spec 1425 127 2679
spec 5380 17 5381
spec 5340 1 5382
spec 5279 5 5383
mp 1329 5384 2679
mp 5257 5385 2679
mp 1335 2679 2679
intro 5387
intro 5388
mp 1337 5386 5389
intro 5390
dne 5391
mp 1334 5392 2679
refl 5
law 5394
subst 515 5 1 5393 5395
= 59 2546
imp 5397 89
all 5398
imp 5399 89
imp 5400 1330
all 5401
imp 5402 89
imp 2093 4753
imp 5404 89
imp 5405 89
imp 571 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
= 59 2832
imp 5415 89
all 5416
imp 5417 89
imp 5418 5269
all 5419
imp 5420 89
imp 5421 5246
imp 5414 5422
imp 1169 3321
all 5424
all 5425
imp 5426 1189
imp 5427 89
imp 5428 89
imp 571 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5044 5437
imp 4241 5438
all 5439
spec 1204 1686 2679
spec 5440 17 5441
spec 5423 1 5442
mp 5235 5443 2679
= 1592 2883
imp 5445 89
all 5446
imp 5447 89
= 1559 2546
imp 5449 89
all 5450
imp 5451 89
imp 5418 1427
all 5453
imp 595 1427
all 5455
imp 5454 5456
imp 5452 5457
imp 1243 1427
all 5459
imp 1429 5460
imp 3744 5461
all 5462
spec 1435 127 2679
spec 5463 1686 5464
spec 5458 17 5465
= 2462 1686
spec 5446 142 2679
= 1 2883
refl 1686
law 5470
subst 5469 1686 2462 4458 5471
mp 5467 5468 5472
intro 5473
mp 5448 5466 5474
mp 5402 5475 2679
mp 1332 2679 5476
intro 5477
mp 5403 5444 5478
subst 5246 1 5 5396 5479
mp 5221 2679 5480
intro 5481
mp 1333 2679 2679
intro 5483
intro 5484
mp 1337 5386 5485
intro 5486
dne 5487
mp 1332 5488 2679
subst 515 5 208 5489 5395
= 400 2189
imp 5491 89
all 5492
imp 5493 89
+ 2194 394
= 17 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
imp 5502 89
imp 2186 5503
imp 5504 89
imp 5505 89
imp 571 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5420 5514
imp 5414 5515
imp 5426 1218
imp 5517 89
imp 5518 89
imp 571 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5042 5527
imp 4241 5528
all 5529
spec 1233 1686 2679
spec 5530 17 5531
spec 5516 1 5532
mp 5235 5533 2679
imp 595 1330
all 5535
imp 5536 1334
imp 5537 89
imp 5402 5538
imp 5538 5402
imp 5540 89
imp 5539 5541
imp 5456 89
imp 5460 5543
imp 5544 89
imp 5454 5545
imp 5545 5454
imp 5547 89
imp 5546 5548
imp 5549 89
= 59 4057
imp 5551 89
all 5552
imp 5553 89
imp 5554 1427
all 5555
imp 1137 1427
all 5557
imp 5558 1889
imp 5559 89
imp 5556 5560
imp 5560 5556
imp 5562 89
imp 5561 5563
imp 5564 89
all 5565
spec 1898 142 2679
spec 5566 127 5567
spec 5550 17 5568
mp 5540 2679 2679
intro 5570
intro 5571
mp 5542 5569 5572
intro 5573
dne 5574
= 1559 142
imp 5576 89
all 5577
imp 5578 89
= 2882 755
imp 5580 89
all 5581
imp 5582 89
imp 5456 5460
imp 5583 5584
= 3271 17
imp 5586 89
all 5587
imp 5588 89
imp 1429 5558
imp 5589 5590
all 5591
spec 1435 142 2679
spec 5592 127 5593
spec 5585 17 5594
mp 5579 5595 2679
mp 1332 5596 2679
mp 5536 2679 5597
mp 1332 5598 2679
intro 5599
mp 5538 5575 5600
mp 5402 5534 5601
subst 5246 208 5 5490 5602
mp 5221 2679 5603
intro 5604
mp 1334 5482 5605
intro 5606
dne 5607
intro 5608
imp 2150 4753
imp 5610 89
imp 5611 89
imp 571 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 5414
spec 5621 1 2679
mp 1329 5622 2679
mp 5235 5609 5623
mp 5221 2679 5624
intro 5625
gen 5626
mp 5175 5194 5627
intro 5628
dne 5629
intro 5630
gen 5631
intro 5632
gen 5633
mp 5036 5173 5634
intro 5635
gen 5636
gen 5637
mp 2636 5018 5638
intro 5639
= 3049 2835
imp 5641 89
all 5642
imp 5643 89
+ 2840 3047
= 17 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5644 5650
imp 5651 89
imp 5652 89
imp 2831 5653
imp 5654 89
imp 5655 89
imp 571 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
+ 3103 17
= 42 5665
+ 1823 1
= 8 5667
= 5 1823
imp 5668 5669
spec 40 1 2679
spec 39 3103 5671
spec 5670 17 5672
+ 5 127
= 5674 1
* 1 127
+ 1823 127
= 5676 5677
= 1 755
= 1 183
refl 6
law 5681
subst 5680 6 142 2679 5682
refl 142
law 5684
subst 5679 142 6 5683 5685
= 576 1
+ 51 5
* 5688 17
+ 51 17
* 5690 127
= 5691 1
+ 17 3103
+ 1 127
= 128 5694
spec 15 17 2679
spec 5695 3103 5696
+ 4876 3103
* 51 127
+ 5699 1823
+ 1 1823
= 5700 5701
refl 5698
law 5703
subst 5702 4876 17 4877 5704
* 5690 1
+ 55 70
= 5706 5707
* 5688 1
+ 55 59
= 5709 5710
all 5711
spec 80 51 2679
spec 5712 5 5713
spec 5708 17 5714
subst 5692 5698 5693 5705 5715
subst 5692 5693 5665 5697 5716
= 576 5676
= 183 1
+ 5 51
= 25 42
spec 15 5 2679
spec 5721 51 5722
+ 17 51
= 1 5724
= 5724 1
+ 5 0
s 5727
+ 17 0
s 5729
= 5730 208
add0 5
law 5732
refl 5728
law 5734
subst 5731 5727 5 5733 5735
addS 5 0
law 5737
subst 5726 5728 6 5736 5738
refl 5720
law 5740
subst 5725 5720 6 5739 5741
subst 5719 5720 5688 5723 5742
* 6 17
refl 5744
law 5745
subst 5718 6 5688 5743 5746
subst 5687 5689 5665 5717 5747
subst 5678 6 142 5686 5748
imp 5579 89
= 250 755
imp 5751 89
all 5752
imp 5753 89
imp 260 5679
imp 595 5755
all 5756
imp 5757 89
imp 5754 5758
imp 5759 89
imp 2928 89
imp 5583 89
= 5694 4438
imp 4345 5763
imp 3787 5764
imp 5762 5765
imp 5761 5766
= 3271 591
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
= 13 3626
imp 3855 5773
imp 4580 5774
imp 5772 5775
imp 3287 5776
all 5777
= 3299 127
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
= 13 3691
imp 4634 5784
imp 2523 5785
imp 5783 5786
imp 3298 5787
all 5788
all 5789
spec 2582 142 2679
spec 5790 127 5791
spec 5778 17 5792
spec 5767 1 5793
mp 5760 5794 2679
mp 5750 5795 2679
mp 4554 5796 2679
mp 2860 5797 2679
subst 5675 161 5665 5749 5798
mp 5666 5673 5799
subst 4345 1 3103 5800 2679
mp 5664 2679 5801
intro 5802
gen 5803
mp 2862 2881 5804
intro 5805
dne 5806
intro 5807
intro 5808
intro 5809
intro 5810
gen 5811
gen 5812
gen 5813
gen 5814
mp 2616 5640 5815
intro 5816
imp 2528 1146
all 5818
all 5819
s 3634
+ 5821 1
= 5822 2549
imp 5823 89
all 5824
imp 5825 89
+ 2554 3634
= 17 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5826 5832
imp 5833 89
imp 5834 89
imp 5820 5835
imp 5836 89
imp 5837 89
imp 571 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
+ 127 142
s 5847
+ 5848 1
= 5849 2549
imp 5850 89
all 5851
imp 5852 89
+ 2554 5847
= 17 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5853 5859
imp 5860 89
imp 5861 89
imp 5820 5862
imp 5863 89
imp 5864 89
imp 571 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 2828 1299
all 5874
all 5875
+ 142 755
s 5877
+ 5878 1
= 5879 2835
imp 5880 89
all 5881
imp 5882 89
+ 2840 5877
= 17 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5883 5889
imp 5890 89
imp 5891 89
imp 5876 5892
imp 5893 89
imp 5894 89
imp 571 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5876 2849
imp 5904 89
imp 5905 89
imp 571 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
+ 5 17
= 5915 1
imp 5914 5916
imp 5903 5917
imp 3239 2133
all 5919
all 5920
imp 5921 3259
imp 5922 89
imp 5923 89
imp 571 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5921 4334
imp 5933 89
imp 5934 89
imp 571 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 119
imp 5932 5944
all 5945
spec 4846 739 4847
spec 5946 13 5947
spec 5918 163 5948
= 435 2835
imp 5950 89
all 5951
imp 5952 89
+ 2840 142
= 17 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5953 5959
imp 5960 89
imp 5961 89
imp 2831 5962
imp 5963 89
imp 5964 89
imp 571 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
= 1968 2835
imp 5974 89
all 5975
imp 5976 89
+ 2840 1966
= 17 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5977 5983
imp 5984 89
imp 5985 89
imp 5876 5986
imp 5987 89
imp 5988 89
imp 571 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 4764 5997
imp 5973 5998
= 1968 3245
imp 6000 89
all 6001
imp 6002 89
+ 3250 1966
= 17 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6003 6009
imp 6010 89
imp 6011 89
imp 5921 6012
imp 6013 89
imp 6014 89
imp 571 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 4814 6023
imp 3270 6024
all 6025
* 2076 901
= 184 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 3321
all 6032
all 6033
* 1099 755
s 6035
* 6036 5
s 6037
= 435 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 142
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
imp 6051 89
imp 6034 6052
imp 6053 89
imp 6054 89
imp 571 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6031 3800
all 6064
all 6065
= 1968 6038
imp 6067 89
all 6068
imp 6069 89
+ 6043 1966
= 17 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
imp 6078 89
imp 6066 6079
imp 6080 89
imp 6081 89
imp 571 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 4842 6090
imp 6063 6091
all 6092
all 6093
imp 2946 89
* 3028 1099
= 59 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 596
all 6101
imp 6102 616
imp 6102 89
imp 6104 630
imp 6105 89
imp 6103 6106
imp 6107 89
imp 590 6108
imp 4588 6109
all 6110
all 6111
= 435 4609
imp 6113 89
all 6114
imp 6115 89
+ 4614 142
= 17 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6116 6122
imp 6123 89
imp 6124 89
imp 6112 6125
imp 6126 89
imp 6127 89
imp 571 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 4588 1299
all 6137
all 6138
= 1968 4609
imp 6140 89
all 6141
imp 6142 89
+ 4614 1966
= 17 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6143 6149
imp 6150 89
imp 6151 89
imp 6139 6152
imp 6153 89
imp 6154 89
imp 571 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 1329 6163
imp 6136 6164
all 6165
all 6166
all 6167
imp 6095 6168
imp 5760 6169
spec 2358 127 2679
spec 6170 17 6171
mp 2508 6172 2679
mp 2509 6173 2679
spec 6094 17 6174
spec 6026 1 6175
spec 5999 5 6176
mp 2574 6177 2679
mp 2523 6178 2679
mp 5873 5949 6179
* 755 1066
= 184 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 1299
all 6186
all 6187
* 127 591
s 6189
* 6190 5
s 6191
= 3354 6192
imp 6193 89
all 6194
imp 6195 89
* 1 6192
+ 6197 2465
= 17 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6196 6203
imp 6204 89
imp 6205 89
imp 6188 6206
imp 6207 89
imp 6208 89
imp 571 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
* 755 1099
= 184 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 2133
all 6223
all 6224
* 127 901
s 6226
* 6227 5
s 6228
= 2464 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 2462
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
imp 6242 89
imp 6225 6243
imp 6244 89
imp 6245 89
imp 571 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
all 6254
imp 4764 6255
spec 2496 17 2679
spec 6256 5 6257
mp 2523 6258 2679
spec 6217 127 6259
mp 5846 6180 6260
intro 6261
intro 6262
intro 6263
intro 6264
gen 6265
gen 6266
gen 6267
gen 6268
mp 2583 5817 6269
intro 6270
* 940 901
= 184 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 1146
all 6277
all 6278
+ 811 1
* 771 5
s 6281
= 6280 6282
imp 6283 89
all 6284
imp 6285 89
* 1 6282
+ 6287 810
= 17 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6286 6293
imp 6294 89
imp 6295 89
imp 6279 6296
imp 6297 89
imp 6298 89
imp 571 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 2493 6307
all 6308
* 0 591
= 184 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 1252
all 6315
all 6316
* 0 127
s 6318
+ 6319 1
* 0 142
s 6321
* 6322 5
s 6323
= 6320 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 6318
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
imp 6337 89
imp 6317 6338
imp 6339 89
imp 6340 89
imp 571 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
ind 2493
imp 894 1146
all 6351
all 6352
+ 6322 1
= 6354 3574
imp 6355 89
all 6356
imp 6357 89
+ 3579 6321
= 17 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6358 6364
imp 6365 89
imp 6366 89
imp 6353 6367
imp 6368 89
imp 6369 89
imp 571 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
* 0 5
= 1 4897
spec 49 5 2679
refl 6379
law 6382
subst 6380 6379 0 6381 6383
= 1 6379
spec 49 1 2679
refl 48
law 6387
subst 6385 48 0 6386 6388
subst 5116 0 48 6389 5166
subst 6378 0 6379 6384 6390
mp 6349 6350 6391
imp 894 1299
all 6393
all 6394
* 434 755
s 6396
+ 6397 1
= 6398 3574
imp 6399 89
all 6400
imp 6401 89
+ 3579 6396
= 17 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6402 6408
imp 6409 89
imp 6410 89
imp 6395 6411
imp 6412 89
imp 6413 89
imp 571 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
+ 17 3724
* 208 17
* 5 127
+ 127 6425
= 6426 1
+ 3724 17
* 6 127
= 1 6429
= 6429 1
* 298 17
* 5688 127
= 6433 1
spec 5695 3724 5696
+ 4876 3724
+ 5699 6425
+ 1 6425
= 6437 6438
refl 6436
law 6440
subst 6439 4876 17 4877 6441
spec 5712 1 5713
spec 5711 17 6443
subst 6434 6436 6423 6442 6444
subst 6434 6423 6428 6435 6445
= 6429 5676
= 6 1
+ 1 51
spec 15 1 2679
spec 14 51 6450
= 1 5720
= 5720 1
+ 1 0
s 6454
= 5728 208
add0 1
law 6457
refl 6455
law 6459
subst 6456 6454 1 6458 6460
addS 1 0
law 6462
subst 6453 6455 208 6461 6463
refl 6449
law 6465
subst 6452 6449 208 6464 6466
subst 6448 6449 298 6451 6467
refl 6424
law 6469
subst 6447 208 298 6468 6470
subst 6431 6432 6428 6446 6471
subst 6430 6424 6428 6472 6470
subst 6427 6428 6424 6473 6435
* 591 1066
+ 1066 6475
= 184 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 1299
all 6481
all 6482
+ 591 3621
s 6484
* 6485 5
s 6486
= 480 6487
imp 6488 89
all 6489
imp 6490 89
* 1 6487
+ 6492 127
= 17 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6491 6498
imp 6499 89
imp 6500 89
imp 6483 6501
imp 6502 89
imp 6503 89
imp 571 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
+ 5 64
* 208 5
= 5693 1
+ 64 5
= 1 5744
= 5744 1
* 298 5
= 5689 1
spec 5721 64 5722
+ 557 64
+ 1 3103
= 5698 6523
spec 56 5 2679
refl 6522
law 6526
subst 6524 557 5 6525 6527
spec 5711 5 6443
subst 6520 6522 6513 6528 6529
subst 6520 6513 6516 6521 6530
= 5744 3724
refl 6514
law 6533
subst 6532 208 298 6468 6534
subst 6518 6519 6516 6531 6535
subst 6517 6514 6516 6536 6534
subst 6515 6516 6514 6537 6521
= 184 6475
imp 6539 89
all 6540
imp 6541 89
imp 6542 1299
all 6543
all 6544
s 3621
* 6546 5
s 6547
= 480 6548
imp 6549 89
all 6550
imp 6551 89
* 1 6548
+ 6553 127
= 17 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6552 6559
imp 6560 89
imp 6561 89
imp 6545 6562
imp 6563 89
imp 6564 89
imp 571 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
= 2418 6487
imp 6574 89
all 6575
imp 6576 89
+ 6492 2416
= 17 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6577 6583
imp 6584 89
imp 6585 89
imp 6483 6586
imp 6587 89
imp 6588 89
imp 571 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6573 6597
+ 1099 591
= 184 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 2133
all 6604
all 6605
+ 591 127
s 6607
+ 6608 1
+ 901 142
s 6610
* 6611 5
s 6612
= 6609 6613
imp 6614 89
all 6615
imp 6616 89
* 1 6613
+ 6618 6607
= 17 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6617 6624
imp 6625 89
imp 6626 89
imp 6606 6627
imp 6628 89
imp 6629 89
imp 571 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 5189 6638
all 6639
imp 1059 3800
all 6641
all 6642
imp 6643 1150
imp 6644 89
imp 6645 89
imp 571 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
+ 1916 591
= 184 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 3800
all 6660
all 6661
+ 1066 142
s 6663
* 6664 5
s 6665
= 2418 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 2416
= 17 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
imp 6679 89
imp 6662 6680
imp 6681 89
imp 6682 89
imp 571 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6654 6691
all 6692
all 6693
imp 4764 6694
spec 2452 17 2679
spec 6695 5 6696
mp 2523 6697 2679
spec 6640 3724 6698
spec 6598 64 6699
mp 2493 6700 2679
subst 6512 6513 6514 6538 6701
subst 6422 6423 6424 6474 6702
intro 6703
gen 6704
mp 6309 6392 6705
intro 6706
gen 6707
gen 6708
mp 2497 6271 6709
intro 6710
imp 1169 1299
all 6712
all 6713
imp 6714 1189
imp 6715 89
imp 6716 89
imp 571 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
+ 1066 1165
= 184 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 1299
all 6731
all 6732
+ 591 434
s 6734
* 6735 5
s 6736
= 2418 6737
imp 6738 89
all 6739
imp 6740 89
* 1 6737
+ 6742 2416
= 17 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6741 6748
imp 6749 89
imp 6750 89
imp 6733 6751
imp 6752 89
imp 6753 89
imp 571 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6725 6762
all 6763
imp 2449 6764
all 6765
+ 901 0
= 184 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 1146
all 6772
all 6773
+ 755 0
s 6775
* 6776 5
s 6777
= 1968 6778
imp 6779 89
all 6780
imp 6781 89
* 1 6778
+ 6783 1966
= 17 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6782 6789
imp 6790 89
imp 6791 89
imp 6774 6792
imp 6793 89
imp 6794 89
imp 571 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 5116 6803
all 6804
ind 2449
+ 1066 0
= 184 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 1299
all 6812
all 6813
+ 591 0
s 6815
* 6816 5
s 6817
= 2418 6818
imp 6819 89
all 6820
imp 6821 89
* 1 6818
+ 6823 2416
= 17 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6822 6829
imp 6830 89
imp 6831 89
imp 6814 6832
imp 6833 89
imp 6834 89
imp 571 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 5121 639
imp 6844 89
imp 6845 89
imp 571 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 5143 2900
imp 6854 6855
imp 575 2133
all 6857
all 6858
imp 6859 4964
imp 6860 89
imp 6861 89
imp 571 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6859 1268
imp 6871 89
imp 6872 89
imp 571 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 119
imp 6870 6882
all 6883
spec 4846 0 4847
spec 6884 0 6885
spec 6856 1 6886
spec 650 17 2679
mp 5105 6887 6888
mp 5116 6889 2679
+ 6776 1
= 6891 3574
imp 6892 89
all 6893
imp 6894 89
+ 3579 6775
= 17 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6895 6901
imp 6902 89
imp 6903 89
imp 6395 6904
imp 6905 89
imp 6906 89
imp 571 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
+ 127 0
= 1 6916
add0 17
law 6918
refl 5729
law 6920
subst 6917 5729 17 6919 6921
= 1 5729
refl 5727
law 6924
subst 6923 5727 5 5733 6925
subst 4764 5 5727 6926 2679
subst 6915 17 5729 6922 6927
subst 6843 0 1 6890 6928
intro 6929
gen 6930
mp 6805 6806 6931
imp 2147 89
all 6933
imp 6654 89
all 6935
imp 6936 89
spec 1238 127 2679
spec 6937 5 6938
+ 1099 1379
= 184 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 2133
all 6945
all 6946
+ 2420 1
+ 901 940
s 6949
* 6950 5
s 6951
= 6948 6952
imp 6953 89
all 6954
imp 6955 89
* 1 6952
+ 6957 2419
= 17 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
imp 6965 89
imp 6947 6966
imp 6967 89
imp 6968 89
imp 571 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
+ 1099 901
= 184 6978
imp 6979 89
all 6980
imp 6981 89
imp 6982 2133
all 6983
all 6984
+ 901 755
s 6986
* 6987 5
s 6988
= 6609 6989
imp 6990 89
all 6991
imp 6992 89
* 1 6989
+ 6994 6607
= 17 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6993 7000
imp 7001 89
imp 7002 89
imp 6985 7003
imp 7004 89
imp 7005 89
imp 571 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 5536 89
+ 1916 2179
= 184 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 3800
all 7021
all 7022
+ 901 127
s 7024
+ 7025 1
s 6726
* 7027 5
s 7028
= 7026 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 7024
= 17 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
imp 7042 89
imp 7023 7043
imp 7044 89
imp 7045 89
imp 571 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 5536 209
imp 7015 119
imp 7056 89
imp 7055 7057
imp 1383 2133
all 7059
all 7060
imp 7061 5210
imp 7062 89
imp 7063 89
imp 571 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 2075 3800
all 7073
all 7074
imp 7075 2109
imp 7076 89
imp 7077 89
imp 571 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 2183 3800
all 7087
all 7088
imp 7089 2303
imp 7090 89
imp 7091 89
imp 571 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 1243 5269
all 7101
imp 7102 1415
imp 7102 89
imp 7104 261
imp 7105 89
imp 7103 7106
imp 7107 89
imp 7100 7108
imp 7086 7109
imp 3757 3874
all 7111
all 7112
imp 7113 4779
imp 7114 89
imp 7115 89
imp 571 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 5297 3874
all 7125
all 7126
imp 7127 5317
imp 7128 89
imp 7129 89
imp 571 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 1137 5329
all 7139
imp 7140 1415
imp 7140 89
imp 7142 261
imp 7143 89
imp 7141 7144
imp 7145 89
imp 7138 7146
imp 7124 7147
all 7148
= 59 3028
imp 7150 89
all 7151
imp 7152 89
imp 7153 596
all 7154
imp 7155 616
imp 7155 89
imp 7157 630
imp 7158 89
imp 7156 7159
imp 7160 89
imp 590 7161
imp 1286 7162
all 7163
all 7164
imp 7165 1361
imp 7166 89
imp 7167 89
imp 571 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 1383 7162
all 7177
all 7178
imp 7179 1403
imp 7180 89
imp 7181 89
imp 571 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 1290 1330
all 7191
imp 7192 1415
imp 7192 89
imp 7194 261
imp 7195 89
imp 7193 7196
imp 7197 89
imp 7190 7198
imp 7176 7199
all 7200
all 7201
spec 1425 142 2679
spec 7202 17 7203
spec 7149 1 7204
spec 7110 5 7205
mp 2147 7206 2679
mp 7072 7207 2679
mp 7056 2679 2679
intro 7209
intro 7210
mp 7058 7208 7211
intro 7212
dne 7213
mp 7015 7214 2679
subst 515 5 1 7215 5395
imp 894 3800
all 7217
all 7218
+ 6611 1
= 7220 3574
imp 7221 89
all 7222
imp 7223 89
+ 3579 6610
= 17 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7224 7230
imp 7231 89
imp 7232 89
imp 7219 7233
imp 7234 89
imp 7235 89
imp 571 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
s 148
+ 142 183
= 2417 1
+ 17 142
+ 51 7248
+ 755 394
= 1 7250
= 7250 1
+ 142 5690
+ 51 127
+ 755 7254
= 7255 1
+ 51 148
+ 51 2416
= 7258 298
+ 755 1
+ 1 755
= 7260 7261
spec 15 142 2679
spec 7262 17 7263
refl 7257
law 7265
subst 7259 148 7248 7264 7266
+ 755 298
+ 51 7260
= 7268 7269
+ 591 8
+ 591 1
+ 5 7272
= 7271 7273
all 7274
spec 34 142 2679
spec 7275 51 7276
spec 7270 17 7277
subst 7256 7257 7249 7267 7278
= 7250 7260
= 394 1
spec 5695 51 5696
+ 127 51
= 1 7283
= 7283 1
s 6916
= 7286 208
refl 5730
law 7288
subst 7287 5729 17 6919 7289
addS 17 0
law 7291
subst 7285 5730 183 7290 7292
refl 5724
law 7294
subst 7284 5724 183 7293 7295
subst 7281 5724 5690 7282 7296
refl 7246
law 7298
subst 7280 183 5690 7297 7299
subst 7252 7253 7249 7279 7300
subst 7251 7246 7249 7301 7299
+ 7248 51
+ 127 755
+ 7304 51
= 7305 1
+ 51 142
+ 17 7307
+ 127 298
+ 51 128
= 7309 7310
+ 142 8
+ 5 143
= 7312 7313
all 7314
spec 34 17 2679
spec 7315 51 7316
spec 7311 142 7317
+ 142 51
+ 17 7319
+ 755 51
+ 127 7321
= 7322 128
spec 7262 51 7263
refl 7320
law 7325
subst 7323 7319 7307 7324 7326
+ 7304 1
+ 127 7260
= 7328 7329
+ 142 5
+ 7331 1
= 7332 7312
all 7333
spec 23 17 2679
spec 7334 142 7335
spec 7330 51 7336
subst 7306 7320 7308 7327 7337
subst 7306 7308 7249 7318 7338
s 7248
= 1 7305
+ 7248 0
s 7342
+ 7304 0
s 7344
= 7345 208
add0 7248
law 7347
refl 7343
law 7349
subst 7346 7342 7248 7348 7350
addS 7248 0
law 7352
subst 7306 7343 7340 7351 7353
refl 7303
law 7355
subst 7341 7303 7340 7354 7356
= 2417 208
refl 7245
law 7359
subst 7358 148 7248 7264 7360
subst 7247 7340 7303 7357 7361
subst 7247 7303 7249 7339 7362
subst 7247 7249 7246 7302 7363
+ 1916 1066
s 7365
= 184 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 3800
all 7371
all 7372
s 2408
s 7374
* 7375 5
s 7376
= 480 7377
imp 7378 89
all 7379
imp 7380 89
* 1 7377
+ 7382 127
= 17 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7381 7388
imp 7389 89
imp 7390 89
imp 7373 7391
imp 7392 89
imp 7393 89
imp 571 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
refl 128
law 7403
= 59 2419
imp 7405 89
all 7406
imp 7407 89
imp 7408 259
imp 595 7409
all 7410
imp 7411 89
= 184 7365
imp 7413 89
all 7414
imp 7415 89
imp 7416 3800
all 7417
all 7418
* 7374 5
s 7420
= 480 7421
imp 7422 89
all 7423
imp 7424 89
* 1 7421
+ 7426 127
= 17 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7425 7432
imp 7433 89
imp 7434 89
imp 7419 7435
imp 7436 89
imp 7437 89
imp 571 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
= 59 6986
imp 7447 89
all 7448
imp 7449 89
imp 7450 259
imp 1243 7451
all 7452
imp 7453 89
imp 7454 7402
imp 7446 7455
imp 1059 3874
all 7457
all 7458
imp 7459 1150
imp 7460 89
imp 7461 89
imp 571 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 1169 3874
all 7471
all 7472
imp 7473 1189
imp 7474 89
imp 7475 89
imp 571 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 1141 7484
imp 7470 7485
all 7486
spec 1204 142 2679
spec 7487 148 7488
spec 7456 128 7489
mp 7014 7490 2679
imp 7411 5536
imp 5536 7411
imp 7493 89
imp 7492 7494
+ 901 17
= 59 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 259
imp 1243 7501
all 7502
imp 7503 5460
imp 5460 7503
imp 7505 89
imp 7504 7506
imp 7507 89
spec 2378 142 2679
spec 7508 17 7509
mp 7492 2679 2679
intro 7511
intro 7512
mp 7495 7510 7513
intro 7514
dne 7515
mp 7411 7516 2679
mp 5536 2679 7517
intro 7518
mp 7412 7491 7519
subst 7402 128 128 7404 7520
subst 7244 7245 7246 7364 7521
subst 7054 1 5 7216 7522
mp 6977 2679 7523
intro 7524
mp 7055 2679 2679
intro 7526
intro 7527
mp 7058 7208 7528
intro 7529
dne 7530
mp 5536 7531 2679
subst 515 5 208 7532 5395
+ 901 434
s 7534
+ 7535 1
= 7536 3574
imp 7537 89
all 7538
imp 7539 89
+ 3579 7534
= 17 7541
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7540 7546
imp 7547 89
imp 7548 89
imp 7219 7549
imp 7550 89
imp 7551 89
imp 571 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
s 128
+ 127 208
s 7331
= 7563 1
+ 51 5694
+ 142 6
= 1 7566
= 7566 1
+ 142 5688
= 7569 1
+ 51 7331
= 7571 298
+ 1 142
= 143 7573
spec 15 127 2679
spec 7574 1 7575
refl 7310
law 7577
subst 7572 128 5694 7576 7578
+ 142 298
+ 51 143
= 7580 7581
+ 755 8
+ 5 7260
= 7583 7584
all 7585
spec 34 127 2679
spec 7586 51 7587
spec 7582 1 7588
subst 7570 7310 7565 7579 7589
= 7566 143
refl 7562
law 7592
subst 7591 208 298 6468 7593
subst 7568 7309 7565 7590 7594
subst 7567 7562 7565 7595 7593
+ 5694 51
+ 5 142
+ 7598 51
= 7599 1
+ 1 7254
+ 5 298
+ 51 8
= 7602 7603
spec 34 1 2679
spec 33 51 7605
spec 7604 127 7606
+ 1 7283
+ 5 7319
= 7609 8
spec 7574 51 7575
refl 7608
law 7612
subst 7610 7283 7254 7611 7613
+ 7598 1
= 7615 7313
spec 23 1 2679
spec 22 127 7617
spec 7616 51 7618
subst 7600 7608 7601 7614 7619
subst 7600 7601 7565 7607 7620
s 5694
= 1 7599
+ 5694 0
s 7624
+ 7598 0
s 7626
= 7627 208
add0 5694
law 7629
refl 7625
law 7631
subst 7628 7624 5694 7630 7632
addS 5694 0
law 7634
subst 7600 7625 7622 7633 7635
refl 7597
law 7637
subst 7623 7597 7622 7636 7638
= 7563 208
refl 7561
law 7641
subst 7640 128 5694 7576 7642
subst 7564 7622 7597 7639 7643
subst 7564 7597 7565 7621 7644
subst 7564 7565 7562 7596 7645
= 400 7377
imp 7647 89
all 7648
imp 7649 89
+ 7382 394
= 17 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7650 7656
imp 7657 89
imp 7658 89
imp 7373 7659
imp 7660 89
imp 7661 89
imp 571 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7453 7670
imp 7446 7671
imp 7473 1218
imp 7673 89
imp 7674 89
imp 571 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 1139 7683
imp 7470 7684
all 7685
spec 1233 142 2679
spec 7686 148 7687
spec 7672 128 7688
mp 7014 7689 2679
mp 7493 2679 2679
intro 7691
intro 7692
mp 7495 7510 7693
intro 7694
dne 7695
mp 5536 7696 2679
mp 7411 7690 7697
subst 7402 7561 7562 7646 7698
subst 7560 7245 7246 7364 7699
subst 7054 208 5 7533 7700
mp 6977 2679 7701
intro 7702
mp 7015 7525 7703
intro 7704
dne 7705
intro 7706
imp 7075 4753
imp 7708 89
imp 7709 89
imp 571 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
= 7026 7421
imp 7719 89
all 7720
imp 7721 89
+ 7426 7024
= 17 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 7722 7728
imp 7729 89
imp 7730 89
imp 7419 7731
imp 7732 89
imp 7733 89
imp 571 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7718 7742
spec 7743 1 2679
mp 2147 7744 2679
mp 7014 7707 7745
mp 6977 2679 7746
intro 7747
gen 7748
mp 6934 6939 7749
intro 7750
dne 7751
intro 7752
gen 7753
intro 7754
gen 7755
mp 6766 6932 7756
intro 7757
gen 7758
gen 7759
mp 2453 6711 7760
intro 7761
= 59 1966
imp 7763 89
all 7764
imp 7765 89
imp 7766 259
imp 880 7767
spec 7768 1 2679
mp 510 7769 2679
= 70 142
imp 7771 89
all 7772
imp 7773 89
= 70 7331
imp 7775 89
all 7776
imp 7777 89
imp 291 7778
imp 7774 7779
spec 2363 1 2679
spec 2362 17 7781
spec 7780 5 7782
mp 510 7783 2679
mp 258 7784 2679
mp 2369 7770 7785
intro 7786
intro 7787
gen 7788
intro 7789
mp 2373 2679 7790
spec 1162 1 2679
mp 510 7792 2679
imp 7778 291
imp 7774 7794
spec 1538 1 2679
spec 1537 17 7796
spec 7795 5 7797
mp 510 7798 2679
mp 2369 7799 2679
mp 258 7793 7800
intro 7801
intro 7802
gen 7803
intro 7804
mp 2374 7791 7805
intro 7806
gen 7807
gen 7808
mp 2379 7762 7809
intro 7810
= 1592 2365
imp 7812 89
all 7813
imp 7814 89
= 1559 1966
imp 7816 89
all 7817
imp 7818 89
* 142 8
= 7820 2365
spec 7817 8 2679
* 755 18
= 7823 1
+ 1590 1592
* 755 17
+ 7826 1557
= 7827 1
= 1558 143
refl 1602
law 7830
subst 7829 1592 17 2679 7831
+ 1 1557
= 7827 7833
refl 7825
law 7835
subst 7834 1590 127 2679 7836
subst 7828 1602 2365 7832 7837
* 755 25
+ 7826 1559
= 7839 7840
* 591 8
+ 3626 2882
= 7842 7843
all 7844
spec 74 142 2679
spec 7845 5 7846
spec 7841 1 7847
subst 7824 7825 2365 7838 7848
mp 7821 7822 7849
intro 7850
mp 7819 2679 7851
intro 7852
gen 7853
mp 3730 2679 7854
intro 7855
dne 7856
mp 7815 2679 7857
intro 7858
gen 7859
mp 333 2679 7860
intro 7861
dne 7862
intro 7863
intro 7864
gen 7865
gen 7866
gen 7867
mp 2364 7811 7868
intro 7869
* 1099 1379
= 184 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 1930
all 7876
all 7877
* 901 940
s 7879
* 7880 5
s 7881
= 435 7882
imp 7883 89
all 7884
imp 7885 89
* 1 7882
+ 7887 142
= 17 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7886 7893
imp 7894 89
imp 7895 89
imp 7878 7896
imp 7897 89
imp 7898 89
imp 571 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7875 1299
all 7908
all 7909
= 1968 7882
imp 7911 89
all 7912
imp 7913 89
+ 7887 1966
= 17 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
imp 7922 89
imp 7910 7923
imp 7924 89
imp 7925 89
imp 571 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 1414 7934
imp 7907 7935
all 7936
all 7937
imp 1996 7938
all 7939
* 1066 0
= 184 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 2542
all 7946
all 7947
* 591 0
s 7949
* 7950 5
s 7951
= 435 7952
imp 7953 89
all 7954
imp 7955 89
* 1 7952
+ 7957 142
= 17 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 7956 7963
imp 7964 89
imp 7965 89
imp 7948 7966
imp 7967 89
imp 7968 89
imp 571 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7945 1146
all 7978
all 7979
= 1968 7952
imp 7981 89
all 7982
imp 7983 89
+ 7957 1966
= 17 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7984 7990
imp 7991 89
imp 7992 89
imp 7980 7993
imp 7994 89
imp 7995 89
imp 571 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 5116 8004
imp 7977 8005
all 8006
all 8007
ind 1996
imp 5224 1361
imp 8010 89
imp 8011 89
imp 571 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
= 1968 1304
imp 8021 89
all 8022
imp 8023 89
+ 1309 1966
= 17 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8024 8030
imp 8031 89
imp 8032 89
imp 1302 8033
imp 8034 89
imp 8035 89
imp 571 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 5143 8044
imp 8020 8045
all 8046
all 8047
* 5 0
* 17 0
= 1 8050
mul0 5
law 8052
refl 8049
law 8054
subst 8051 8049 0 8053 8055
= 1 18
= 13 5
imp 5069 4964
imp 8059 89
imp 8060 89
imp 571 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 575 1930
all 8070
all 8071
imp 8072 1268
imp 8073 89
imp 8074 89
imp 571 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 206
spec 1281 739 2679
spec 8084 5 8085
mp 8069 8086 2679
subst 515 5 0 8087 5395
spec 3 1 2679
subst 8058 0 5 8088 8089
refl 8
law 8091
subst 8057 8 1 8090 8092
subst 5143 1 8 8093 2679
intro 8094
intro 8095
gen 8096
gen 8097
subst 8048 0 8049 8056 8098
mp 8008 8009 8099
= 127 208
imp 8101 89
all 8102
spec 213 17 2679
= 0 17
spec 2902 17 2903
spec 2914 17 2919
mp 2912 8107 2921
mp 1903 2679 2679
intro 8109
intro 8110
mp 1908 2679 8111
intro 8112
dne 8113
mp 1903 8108 8114
mp 876 8106 8115
refl 17
law 8117
subst 1472 17 0 2679 8118
mp 8105 8116 8119
intro 8120
mp 1790 8104 8121
* 1916 2179
= 184 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 2090
all 8128
all 8129
* 1066 1165
s 8131
* 8132 5
s 8133
= 435 8134
imp 8135 89
all 8136
imp 8137 89
* 1 8134
+ 8139 142
= 17 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8138 8145
imp 8146 89
imp 8147 89
imp 8130 8148
imp 8149 89
imp 8150 89
imp 571 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8127 2133
all 8160
all 8161
= 1968 8134
imp 8163 89
all 8164
imp 8165 89
+ 8139 1966
= 17 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8166 8172
imp 8173 89
imp 8174 89
imp 8162 8175
imp 8176 89
imp 8177 89
imp 571 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 2314 8186
imp 8159 8187
all 8188
all 8189
imp 1286 3321
all 8191
all 8192
imp 8193 1361
imp 8194 89
imp 8195 89
imp 571 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 4820 8033
imp 8205 89
imp 8206 89
imp 571 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 5328 8215
imp 8204 8216
all 8217
all 8218
+ 163 208
* 127 6
+ 3724 6
* 1 183
= 8222 8223
refl 127
law 8225
subst 2502 127 208 2679 8226
+ 5744 6
= 8228 1
+ 1 6516
+ 51 8230
* 208 6
* 6 183
= 1 8233
= 8233 1
* 298 5688
* 5688 5690
= 8237 1
+ 1 64
+ 5688 8239
+ 5 3103
+ 5690 8241
= 8242 1
+ 5 8239
+ 51 8244
+ 17 8241
+ 51 8246
= 8247 298
= 8246 1
+ 1 6513
+ 5 5693
= 8251 8
refl 8250
law 8253
subst 8252 6513 6516 6521 8254
+ 127 8
+ 5 128
= 8256 8257
all 8258
spec 34 5 2679
spec 8259 1 8260
spec 32 64 8261
subst 8249 8250 8230 8255 8262
refl 8245
law 8264
subst 8248 8244 8230 8263 8265
+ 5690 1
+ 51 25
= 8267 8268
+ 5688 1
= 8270 7603
all 8271
spec 23 51 2679
spec 8272 5 8273
spec 8269 8239 8274
subst 8243 8245 8231 8266 8275
* 51 5688
* 1 5688
+ 8277 8278
* 51 5690
* 5 5690
+ 8280 8281
= 8282 1
+ 5688 8278
+ 5690 8281
= 8285 8267
= 8281 1
+ 52 64
* 5 51
+ 8289 3103
= 8290 6523
spec 53 1 2679
refl 8288
law 8293
subst 8291 52 1 8292 8294
* 5 298
+ 8289 59
= 8296 8297
spec 74 1 2679
spec 73 51 8299
spec 8298 5 8300
subst 8287 8288 8239 8295 8301
refl 8284
law 8303
subst 8286 8278 8239 8302 8304
+ 1 8281
= 8282 8306
= 8280 1
+ 350 557
+ 350 4876
= 8310 1
+ 51 557
+ 51 4876
= 8313 298
refl 8312
law 8315
subst 8314 557 5 6525 8316
+ 1 4876
= 8310 8318
spec 56 51 2679
refl 8309
law 8321
subst 8319 350 51 8320 8322
subst 8311 8312 5688 8317 8323
* 51 298
+ 350 55
= 8325 8326
* 51 8
+ 557 55
= 8328 8329
all 8330
spec 74 51 2679
spec 8331 51 8332
spec 8327 5 8333
subst 8308 8309 5688 8324 8334
refl 8279
law 8336
subst 8307 8277 5688 8335 8337
subst 8283 8284 8240 8305 8338
spec 5711 5688 6443
subst 8238 8279 8240 8339 8340
subst 8238 8240 8231 8276 8341
* 298 6
* 5688 183
= 8344 5709
refl 8343
law 8346
subst 8345 6 5688 5743 8347
= 8233 8223
refl 8232
law 8350
subst 8349 208 298 6468 8351
subst 8235 8343 8236 8348 8352
subst 8235 8236 8231 8342 8353
subst 8234 8232 8231 8354 8351
+ 6516 298
+ 5665 5688
= 8357 1
+ 51 13
+ 64 8359
+ 51 5915
+ 3103 8361
= 8362 1
+ 64 13
+ 51 8364
+ 3103 5915
+ 51 8366
= 8367 298
+ 3103 8
+ 3103 1
+ 5 8370
= 8369 8371
+ 1823 8
+ 5 5667
= 8373 8374
all 8375
spec 34 64 2679
spec 8376 1 8377
spec 8372 5 8378
refl 8365
law 8380
subst 8368 8364 8230 8379 8381
+ 3103 298
+ 51 8370
= 8383 8384
spec 8376 51 8377
spec 8385 13 8386
subst 8363 8365 8231 8382 8387
+ 64 7602
+ 17 5688
+ 3103 8390
= 8391 8370
= 8390 1
+ 51 18
= 8394 298
spec 5721 1 5722
refl 7603
law 8397
subst 8395 8 13 8396 8398
+ 17 298
= 8400 8268
spec 8259 51 8260
spec 8401 1 8402
subst 8393 7603 8359 8399 8403
refl 8389
law 8405
subst 8392 7602 8359 8404 8406
+ 5665 1
+ 3103 25
= 8408 8409
+ 1823 5
+ 8411 1
= 8412 8373
all 8413
spec 23 64 2679
spec 8414 5 8415
spec 8410 298 8416
subst 8358 8389 8360 8407 8417
subst 8358 8360 8231 8388 8418
+ 6516 208
+ 5665 6
= 8421 8408
refl 8420
law 8423
subst 8422 208 298 6468 8424
+ 1 6
= 8228 8426
+ 6514 208
refl 8428
law 8429
subst 8427 6514 6516 6536 8430
subst 8229 8420 8356 8425 8431
subst 8229 8356 8231 8419 8432
subst 8229 8231 8232 8355 8433
subst 8224 208 127 8227 8434
* 2076 1099
+ 8436 1379
= 184 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 3321
all 8442
all 8443
+ 1911 940
s 8445
* 8446 5
s 8447
= 435 8448
imp 8449 89
all 8450
imp 8451 89
* 1 8448
+ 8453 142
= 17 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8452 8459
imp 8460 89
imp 8461 89
imp 8444 8462
imp 8463 89
imp 8464 89
imp 571 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8441 3800
all 8474
all 8475
= 1968 8448
imp 8477 89
all 8478
imp 8479 89
+ 8453 1966
= 17 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8480 8486
imp 8487 89
imp 8488 89
imp 8476 8489
imp 8490 89
imp 8491 89
imp 571 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 5328 8500
imp 8473 8501
all 8502
all 8503
imp 1695 8504
= 184 2252
imp 8506 89
all 8507
imp 8508 89
imp 8509 2090
all 8510
all 8511
s 2261
* 8513 5
s 8514
= 435 8515
imp 8516 89
all 8517
imp 8518 89
* 1 8515
+ 8520 142
= 17 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
imp 8528 89
imp 8512 8529
imp 8530 89
imp 8531 89
imp 571 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8509 2133
all 8541
all 8542
= 1968 8515
imp 8544 89
all 8545
imp 8546 89
+ 8520 1966
= 17 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8547 8553
imp 8554 89
imp 8555 89
imp 8543 8556
imp 8557 89
imp 8558 89
imp 571 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 5620 8567
imp 8540 8568
all 8569
all 8570
= 7 591
imp 8572 89
all 8573
imp 8574 89
* 2952 1066
+ 8576 1379
= 184 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 3416
all 8582
all 8583
* 1916 591
+ 8585 940
s 8586
* 8587 5
s 8588
= 435 8589
imp 8590 89
all 8591
imp 8592 89
* 1 8589
+ 8594 142
= 17 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8593 8600
imp 8601 89
imp 8602 89
imp 8584 8603
imp 8604 89
imp 8605 89
imp 571 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 2183 3874
all 8615
all 8616
imp 8617 2303
imp 8618 89
imp 8619 89
imp 571 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8581 3874
all 8629
all 8630
= 1968 8589
imp 8632 89
all 8633
imp 8634 89
+ 8594 1966
= 17 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 8635 8641
imp 8642 89
imp 8643 89
imp 8631 8644
imp 8645 89
imp 8646 89
imp 571 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8628 8655
imp 8614 8656
all 8657
all 8658
imp 8575 8659
all 8660
imp 6094 8661
imp 5750 8662
imp 5760 8663
imp 3744 89
= 7 901
imp 8666 89
all 8667
imp 8668 89
+ 4589 1379
= 184 8670
imp 8671 89
all 8672
imp 8673 89
* 3111 1916
= 59 8675
imp 8676 89
all 8677
imp 8678 89
imp 8679 596
all 8680
imp 8681 616
imp 8681 89
imp 8683 630
imp 8684 89
imp 8682 8685
imp 8686 89
imp 590 8687
imp 8674 8688
all 8689
all 8690
* 2076 591
+ 8692 940
s 8693
* 8694 5
s 8695
= 435 8696
imp 8697 89
all 8698
imp 8699 89
* 1 8696
+ 8701 142
= 17 8702
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
imp 8700 8707
imp 8708 89
imp 8709 89
imp 8691 8710
imp 8711 89
imp 8712 89
imp 571 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8674 2133
all 8722
all 8723
= 1968 8696
imp 8725 89
all 8726
imp 8727 89
+ 8701 1966
= 17 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8728 8734
imp 8735 89
imp 8736 89
imp 8724 8737
imp 8738 89
imp 8739 89
imp 571 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 2314 8748
imp 8721 8749
all 8750
all 8751
imp 8669 8752
all 8753
imp 6167 8754
imp 8665 8755
imp 5761 8756
all 8757
spec 2352 127 2679
spec 8758 17 8759
spec 8664 5 8760
mp 2508 8761 2679
mp 2509 8762 2679
mp 8571 8763 2679
spec 8505 1 8764
imp 6448 201
spec 125 208 2679
spec 8766 127 8767
mp 2584 8768 8227
mp 1654 8765 8769
subst 8219 8220 8221 8435 8770
mp 8190 2679 8771
intro 8772
gen 8773
mp 8103 8122 8774
intro 8775
dne 8776
intro 8777
gen 8778
mp 7940 8100 8779
intro 8780
intro 8781
gen 8782
gen 8783
mp 2359 7870 8784
intro 8785
= 600 142
imp 8787 89
all 8788
imp 8789 89
+ 2252 5301
= 184 8791
imp 8792 89
all 8793
imp 8794 89
imp 8795 2090
all 8796
all 8797
+ 2261 1387
s 8799
* 8800 5
s 8801
= 435 8802
imp 8803 89
all 8804
imp 8805 89
* 1 8802
+ 8807 142
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8806 8813
imp 8814 89
imp 8815 89
imp 8798 8816
imp 8817 89
imp 8818 89
imp 571 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8795 2133
all 8828
all 8829
= 1968 8802
imp 8831 89
all 8832
imp 8833 89
+ 8807 1966
= 17 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8834 8840
imp 8841 89
imp 8842 89
imp 8830 8843
imp 8844 89
imp 8845 89
imp 571 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 2314 8854
imp 8827 8855
all 8856
all 8857
imp 8790 8858
imp 2346 8859
all 8860
+ 1911 51
= 184 8862
imp 8863 89
all 8864
imp 8865 89
imp 8866 1930
all 8867
all 8868
+ 1934 51
s 8870
* 8871 5
s 8872
= 435 8873
imp 8874 89
all 8875
imp 8876 89
* 1 8873
+ 8878 142
= 17 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8877 8884
imp 8885 89
imp 8886 89
imp 8869 8887
imp 8888 89
imp 8889 89
imp 571 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8866 1299
all 8899
all 8900
= 1968 8873
imp 8902 89
all 8903
imp 8904 89
+ 8878 1966
= 17 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8905 8911
imp 8912 89
imp 8913 89
imp 8901 8914
imp 8915 89
imp 8916 89
imp 571 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 1414 8925
imp 8898 8926
all 8927
all 8928
imp 876 8929
ind 2346
imp 1286 2090
all 8932
all 8933
imp 8934 1361
imp 8935 89
imp 8936 89
imp 571 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 2136 8033
imp 8946 89
imp 8947 89
imp 571 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 2314 8956
imp 8945 8957
all 8958
all 8959
+ 70 51
s 163
= 8962 1
+ 51 3724
+ 163 51
= 1 8965
= 8965 1
+ 3724 51
+ 6425 1
= 8969 6438
spec 15 3724 2679
spec 8970 51 8971
= 8965 6449
= 330 5676
spec 66 17 2679
spec 8974 1 8975
refl 8961
law 8977
subst 8973 70 3724 8976 8978
subst 8967 8968 8964 8972 8979
subst 8966 8961 8964 8980 8978
s 3724
+ 6425 51
= 1 8983
= 8983 1
+ 3724 0
s 8986
+ 6425 0
s 8988
= 8989 208
add0 3724
law 8991
refl 8987
law 8993
subst 8990 8986 3724 8992 8994
addS 3724 0
law 8996
subst 8985 8987 8982 8995 8997
refl 8968
law 8999
subst 8984 8968 8982 8998 9000
= 8962 208
refl 789
law 9003
subst 9002 70 3724 8976 9004
subst 8963 8982 8968 9001 9005
subst 8963 8968 8964 8972 9006
subst 8963 8964 8961 8981 9007
imp 2773 2090
all 9009
all 9010
= 435 2794
imp 9012 89
all 9013
imp 9014 89
+ 2799 142
= 17 9016
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
imp 9015 9021
imp 9022 89
imp 9023 89
imp 9011 9024
imp 9025 89
imp 9026 89
imp 571 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 2773 2133
all 9036
all 9037
= 1968 2794
imp 9039 89
all 9040
imp 9041 89
+ 2799 1966
= 17 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 9042 9048
imp 9049 89
imp 9050 89
imp 9038 9051
imp 9052 89
imp 9053 89
imp 571 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 2147 9062
imp 9035 9063
all 9064
all 9065
s 2769
= 184 9067
imp 9068 89
all 9069
imp 9070 89
imp 9071 2090
all 9072
all 9073
s 2792
* 9075 5
s 9076
= 435 9077
imp 9078 89
all 9079
imp 9080 89
* 1 9077
+ 9082 142
= 17 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9081 9088
imp 9089 89
imp 9090 89
imp 9074 9091
imp 9092 89
imp 9093 89
imp 571 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 7061 1403
imp 9103 89
imp 9104 89
imp 571 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9071 2133
all 9114
all 9115
= 1968 9077
imp 9117 89
all 9118
imp 9119 89
+ 9082 1966
= 17 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9120 9126
imp 9127 89
imp 9128 89
imp 9116 9129
imp 9130 89
imp 9131 89
imp 571 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 9113 9140
imp 9102 9141
all 9142
all 9143
imp 9066 9144
imp 2509 9145
imp 2508 9146
imp 4518 89
* 2952 1099
= 59 9149
imp 9150 89
all 9151
imp 9152 89
imp 9153 596
all 9154
imp 9155 616
imp 9155 89
imp 9157 630
imp 9158 89
imp 9156 9159
imp 9160 89
imp 590 9161
imp 6031 9162
all 9163
all 9164
imp 9165 6052
imp 9166 89
imp 9167 89
imp 571 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 6031 1299
all 9177
all 9178
imp 9179 6079
imp 9180 89
imp 9181 89
imp 571 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 1329 9190
imp 9176 9191
all 9192
all 9193
s 6027
= 184 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 9162
all 9200
all 9201
s 6036
* 9203 5
s 9204
= 435 9205
imp 9206 89
all 9207
imp 9208 89
* 1 9205
+ 9210 142
= 17 9211
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9209 9216
imp 9217 89
imp 9218 89
imp 9202 9219
imp 9220 89
imp 9221 89
imp 571 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9199 1299
all 9231
all 9232
= 1968 9205
imp 9234 89
all 9235
imp 9236 89
+ 9210 1966
= 17 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9237 9243
imp 9244 89
imp 9245 89
imp 9233 9246
imp 9247 89
imp 9248 89
imp 571 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 1414 9257
imp 9230 9258
all 9259
all 9260
imp 9194 9261
imp 9148 9262
imp 5760 9263
all 9264
spec 2068 17 2679
spec 9265 5 9266
spec 9147 1 9267
mp 1909 9268 2679
mp 1910 9269 2679
mp 1996 9270 2679
subst 8960 789 8961 9008 9271
intro 9272
mp 8930 8931 9273
s 8220
s 208
+ 163 9276
+ 161 6
s 9278
= 9279 1
+ 51 6438
+ 51 9281
+ 161 599
= 1 9283
= 9283 1
+ 51 298
+ 6425 9286
+ 51 5688
+ 1818 9288
= 9289 1
+ 6425 298
+ 51 9291
+ 1818 5688
+ 51 9293
= 9294 298
= 9293 1
+ 51 8969
+ 1818 5
+ 51 9298
= 9299 298
+ 1818 1
+ 1 1818
= 9301 9302
spec 15 6425 2679
spec 9303 1 9304
refl 9297
law 9306
subst 9300 8969 6438 9305 9307
+ 1818 298
+ 51 9301
= 9309 9310
+ 2465 8
+ 2465 1
+ 5 9313
= 9312 9314
all 9315
spec 34 6425 2679
spec 9316 51 9317
spec 9311 1 9318
subst 9296 9297 9281 9308 9319
refl 9292
law 9321
subst 9295 9291 9281 9320 9322
spec 9311 298 9318
subst 9290 9292 9282 9323 9324
+ 6425 9276
+ 1818 599
= 9327 9301
= 599 1
+ 298 51
+ 5688 51
= 9331 1
+ 51 6449
+ 51 5720
= 9334 298
refl 9333
law 9336
subst 9335 6449 298 6451 9337
spec 8272 1 8273
spec 8271 51 9339
subst 9332 9333 9286 9338 9340
s 298
= 1 9331
+ 298 0
s 9344
+ 5688 0
s 9346
= 9347 208
add0 298
law 9349
refl 9345
law 9351
subst 9348 9344 298 9350 9352
addS 298 0
law 9354
subst 9332 9345 9342 9353 9355
refl 9330
law 9357
subst 9343 9330 9342 9356 9358
= 599 208
refl 9276
law 9361
subst 9360 208 298 6468 9362
subst 9329 9342 9330 9359 9363
subst 9329 9330 9286 9341 9364
refl 9326
law 9366
subst 9328 9276 9286 9365 9367
+ 1 599
= 9283 9369
= 1592 4496
spec 66 127 2679
spec 9371 5 9372
refl 9277
law 9374
subst 9370 163 6425 9373 9375
subst 9285 9326 9287 9368 9376
subst 9285 9287 9282 9325 9377
subst 9284 9277 9282 9378 9375
+ 9281 51
+ 5 1818
+ 51 9381
+ 9382 51
= 9383 1
+ 6438 51
+ 51 9385
+ 9381 51
+ 51 9387
= 9388 298
= 9387 1
+ 51 6425
+ 1 9391
spec 7604 6425 7606
+ 1 8983
+ 1818 51
+ 5 9395
= 9396 8
spec 9303 51 9304
refl 9394
law 9399
subst 9397 8983 9391 9398 9400
+ 9381 1
+ 5 9301
= 9402 9403
spec 22 6425 7617
spec 9404 51 9405
subst 9390 9394 9392 9401 9406
subst 9390 9392 9281 9393 9407
refl 9386
law 9409
subst 9389 9385 9281 9408 9410
+ 9382 1
+ 51 9402
= 9412 9413
spec 8272 6438 8273
spec 9414 51 9415
subst 9384 9386 9282 9411 9416
s 9281
= 1 9383
+ 9281 0
s 9420
+ 9382 0
s 9422
= 9423 208
add0 9281
law 9425
refl 9421
law 9427
subst 9424 9420 9281 9426 9428
addS 9281 0
law 9430
subst 9384 9421 9418 9429 9431
refl 9380
law 9433
subst 9419 9380 9418 9432 9434
= 9279 208
= 9278 1
+ 6425 208
+ 1818 6
= 9439 9301
refl 9438
law 9441
subst 9440 208 298 6468 9442
= 9278 8426
refl 8220
law 9445
subst 9444 163 6425 9373 9446
subst 9437 9438 9291 9443 9447
subst 9437 9291 9281 9320 9448
refl 9275
law 9450
subst 9436 8220 9281 9449 9451
subst 9280 9418 9380 9435 9452
subst 9280 9380 9282 9417 9453
subst 9280 9282 9277 9379 9454
+ 4438 183
= 59 9456
imp 9457 89
all 9458
imp 9459 89
imp 9460 259
imp 759 9461
all 9462
+ 3634 394
= 59 9464
imp 9465 89
all 9466
imp 9467 89
imp 9468 259
imp 595 9469
all 9470
+ 8436 2179
= 184 9472
imp 9473 89
all 9474
imp 9475 89
imp 9476 3321
all 9477
all 9478
+ 1911 1165
s 9480
* 9481 5
s 9482
= 435 9483
imp 9484 89
all 9485
imp 9486 89
* 1 9483
+ 9488 142
= 17 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
imp 9487 9494
imp 9495 89
imp 9496 89
imp 9479 9497
imp 9498 89
imp 9499 89
imp 571 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9476 3800
all 9509
all 9510
= 1968 9483
imp 9512 89
all 9513
imp 9514 89
+ 9488 1966
= 17 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9515 9521
imp 9522 89
imp 9523 89
imp 9511 9524
imp 9525 89
imp 9526 89
imp 571 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 4842 9535
imp 9508 9536
all 9537
all 9538
s 9472
= 184 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 3321
all 9545
all 9546
s 9481
* 9548 5
s 9549
= 435 9550
imp 9551 89
all 9552
imp 9553 89
* 1 9550
+ 9555 142
= 17 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9554 9561
imp 9562 89
imp 9563 89
imp 9547 9564
imp 9565 89
imp 9566 89
imp 571 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9544 3800
all 9576
all 9577
= 1968 9550
imp 9579 89
all 9580
imp 9581 89
+ 9555 1966
= 17 9583
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 9582 9588
imp 9589 89
imp 9590 89
imp 9578 9591
imp 9592 89
imp 9593 89
imp 571 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 4842 9602
imp 9575 9603
all 9604
all 9605
imp 9539 9606
imp 9471 9607
imp 2075 3416
all 9609
all 9610
imp 9611 2109
imp 9612 89
imp 9613 89
imp 571 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 5343 1318
imp 9623 89
imp 9624 89
imp 571 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 2075 3874
all 9634
all 9635
imp 9636 2163
imp 9637 89
imp 9638 89
imp 571 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9633 9647
imp 9622 9648
all 9649
all 9650
imp 2183 3416
all 9652
all 9653
imp 9654 2203
imp 9655 89
imp 9656 89
imp 571 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 8617 2230
imp 9666 89
imp 9667 89
imp 571 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9633 9676
imp 9665 9677
all 9678
all 9679
imp 9651 9680
imp 1245 9681
all 9682
imp 2075 8688
all 9684
all 9685
imp 9686 2109
imp 9687 89
imp 9688 89
imp 571 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 2175
all 9698
all 9699
imp 2183 8688
all 9701
all 9702
imp 9703 2203
imp 9704 89
imp 9705 89
imp 571 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 2242
all 9715
all 9716
imp 9700 9717
imp 1139 9718
all 9719
all 9720
spec 2250 127 2679
spec 9721 17 9722
spec 9683 8220 9723
spec 9608 6 9724
= 1559 9456
imp 9726 89
all 9727
imp 9728 89
+ 601 1
= 9730 183
imp 9731 89
all 9732
imp 9733 89
spec 196 6 2679
= 7260 183
imp 9736 89
all 9737
imp 9738 89
= 9730 755
imp 9740 89
all 9741
imp 9742 89
= 400 591
imp 9744 89
all 9745
imp 9746 89
= 7272 5
imp 9748 89
all 9749
imp 9750 89
= 400 5
imp 9752 89
all 9753
imp 9754 89
imp 9751 9755
imp 9747 9756
+ 1173 1
= 9758 17
imp 9759 89
all 9760
imp 9761 89
= 9758 5
imp 9763 89
all 9764
imp 9765 89
imp 123 9766
imp 9762 9767
all 9768
spec 140 599 2679
spec 9769 142 9770
spec 9757 6 9771
mp 9743 9772 2679
= 6 0
imp 9774 89
= 1559 183
imp 9776 89
all 9777
imp 9778 89
= 2882 5
imp 9780 89
all 9781
imp 9782 89
imp 207 9751
imp 9783 9784
spec 312 142 2679
spec 9785 6 9786
= 1559 4438
imp 9788 89
all 9789
imp 9790 89
= 2882 3634
imp 9792 89
all 9793
imp 9794 89
+ 3634 5
= 2882 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 9783
imp 9795 9801
= 3271 18
imp 9803 89
all 9804
imp 9805 89
imp 9806 4261
imp 5589 9807
all 9808
spec 1538 142 2679
spec 9809 161 9810
spec 9802 6 9811
= 161 161
spec 9789 17 2679
refl 161
law 9815
mp 9813 9814 9816
intro 9817
mp 9791 9812 9818
mp 9729 9819 2679
mp 9779 9787 9820
nz 5
law 9822
mp 9775 9821 9823
mp 9739 9773 9824
mp 9734 9735 9825
intro 9826
mp 5757 2679 2679
intro 9828
intro 9829
mp 5759 2679 9830
intro 9831
dne 9832
spec 5756 1 9833
mp 759 9834 2679
mp 260 9835 2679
subst 9468 1 142 9836 2679
mp 9729 9827 9837
intro 9838
dne 9839
intro 9840
intro 9841
gen 9842
mp 9463 9725 9843
= 7 599
imp 9845 89
all 9846
imp 9847 89
= 184 601
imp 9849 89
all 9850
imp 9851 89
= 9730 5
imp 9853 89
all 9854
imp 9855 89
imp 9856 201
imp 9852 9857
spec 2709 9276 2710
spec 9858 127 9859
spec 190 1 2679
spec 189 208 9861
spec 117 1 2679
mp 117 9862 9863
mp 9848 9860 9864
mp 8790 9865 2679
mp 1654 2679 9866
mp 2345 9844 9867
subst 8219 9275 9277 9455 9868
intro 9869
intro 9870
gen 9871
mp 8861 9274 9872
intro 9873
intro 9874
intro 9875
gen 9876
gen 9877
gen 9878
mp 2353 8786 9879
intro 9880
imp 3757 3321
all 9882
all 9883
imp 9884 4803
imp 9885 89
imp 9886 89
imp 571 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 1059 3416
all 9898
all 9899
imp 9900 1150
imp 9901 89
imp 9902 89
imp 571 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
spec 1238 2883 2679
spec 9914 127 9915
+ 755 142
s 9917
+ 9918 1
= 9919 5303
imp 9920 89
all 9921
imp 9922 89
+ 5308 9917
= 17 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 9923 9929
imp 9930 89
imp 9931 89
imp 5300 9932
imp 9933 89
imp 9934 89
imp 571 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
= 5849 3762
imp 9944 89
all 9945
imp 9946 89
+ 3767 5847
= 17 9948
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
imp 9947 9953
imp 9954 89
imp 9955 89
imp 5282 9956
imp 9957 89
imp 9958 89
imp 571 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
s 1916
= 184 9968
imp 9969 89
all 9970
imp 9971 89
imp 9972 3874
all 9973
all 9974
s 2179
* 9976 5
s 9977
= 480 9978
imp 9979 89
all 9980
imp 9981 89
* 1 9978
+ 9983 127
= 17 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 9982 9989
imp 9990 89
imp 9991 89
imp 9975 9992
imp 9993 89
imp 9994 89
imp 571 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
= 5915 42
imp 5040 5329
all 10005
imp 10006 89
= 17 208
imp 10006 10008
imp 10007 1702
imp 10010 89
imp 10009 10011
imp 5297 3321
all 10013
all 10014
= 2970 5303
imp 10016 89
all 10017
imp 10018 89
+ 5308 755
= 17 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10019 10025
imp 10026 89
imp 10027 89
imp 10015 10028
imp 10029 89
imp 10030 89
imp 571 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 3791 3416
all 10040
all 10041
imp 10042 4569
imp 10043 89
imp 10044 89
imp 571 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 9972 3416
all 10054
all 10055
imp 10056 9992
imp 10057 89
imp 10058 89
imp 571 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 1243 259
imp 2533 10068
all 10069
imp 10070 1415
imp 10070 89
imp 10072 261
imp 10073 89
imp 10071 10074
imp 10075 89
imp 10067 10076
imp 10053 10077
= 59 3186
imp 10079 89
all 10080
imp 10081 89
imp 10082 596
all 10083
imp 10084 616
imp 10084 89
imp 10086 630
imp 10087 89
imp 10085 10088
imp 10089 89
imp 590 10090
imp 3861 10091
all 10092
all 10093
imp 10094 3894
imp 10095 89
imp 10096 89
imp 571 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
s 2076
= 184 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 10091
all 10111
all 10112
s 3878
* 10114 5
s 10115
= 480 10116
imp 10117 89
all 10118
imp 10119 89
* 1 10116
+ 10121 127
= 17 10122
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
imp 10120 10127
imp 10128 89
imp 10129 89
imp 10113 10130
imp 10131 89
imp 10132 89
imp 571 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 1137 259
imp 1921 10142
all 10143
imp 10144 1415
imp 10144 89
imp 10146 261
imp 10147 89
imp 10145 10148
imp 10149 89
imp 10141 10150
imp 10105 10151
all 10152
* 3185 3111
= 59 10154
imp 10155 89
all 10156
imp 10157 89
imp 10158 596
all 10159
imp 10160 616
imp 10160 89
imp 10162 630
imp 10163 89
imp 10161 10164
imp 10165 89
imp 590 10166
imp 1286 10167
all 10168
all 10169
imp 10170 1361
imp 10171 89
imp 10172 89
imp 571 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 1383 10167
all 10182
all 10183
imp 10184 1403
imp 10185 89
imp 10186 89
imp 571 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 2081 1330
all 10196
imp 10197 1415
imp 10197 89
imp 10199 261
imp 10200 89
imp 10198 10201
imp 10202 89
imp 10195 10203
imp 10181 10204
all 10205
all 10206
spec 1425 2546 2679
spec 10207 142 10208
spec 10153 1 10209
spec 10078 17 10210
mp 9895 10211 2679
mp 10039 10212 2679
mp 10010 2679 2679
intro 10214
intro 10215
mp 10012 10213 10216
intro 10217
dne 10218
= 2882 2832
imp 10220 89
all 10221
imp 10222 89
= 3271 2524
imp 10224 89
all 10225
imp 10226 89
imp 2533 1427
all 10228
imp 10229 5558
imp 10227 10230
= 3299 17
imp 10232 89
all 10233
imp 10234 89
imp 1290 1427
all 10236
imp 1429 10237
imp 10235 10238
all 10239
spec 1435 755 2679
spec 10240 2546 10241
spec 10231 142 10242
= 3603 2546
spec 10221 591 2679
= 1 2832
refl 2546
law 10247
subst 10246 2546 3603 3617 10248
mp 10244 10245 10249
intro 10250
mp 10223 10243 10251
mp 10006 10252 2679
mp 5331 2679 10253
intro 10254
mp 10007 10219 10255
subst 1472 17 1 10256 8118
refl 13
law 10258
subst 10004 1 17 10257 10259
imp 3791 3874
all 10261
all 10262
= 480 3806
imp 10264 89
all 10265
imp 10266 89
+ 3811 127
= 17 10268
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 10267 10273
imp 10274 89
imp 10275 89
imp 10263 10276
imp 10277 89
imp 10278 89
imp 571 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 1137 10068
all 10288
imp 10289 89
imp 10290 10003
imp 10287 10291
imp 1059 7162
all 10293
all 10294
imp 10295 1150
imp 10296 89
imp 10297 89
imp 571 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 1169 7162
all 10307
all 10308
imp 10309 1189
imp 10310 89
imp 10311 89
imp 571 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 1294 10320
imp 10306 10321
all 10322
spec 1204 755 2679
spec 10323 142 10324
spec 10292 13 10325
mp 9967 10326 2679
mp 5333 10327 2679
subst 10003 13 18 10260 10328
mp 9943 2679 10329
intro 10330
s 13
s 5915
= 10333 42
mp 10009 2679 2679
intro 10335
intro 10336
mp 10012 10213 10337
intro 10338
dne 10339
imp 7140 5333
imp 10341 89
imp 10006 10342
imp 10342 10006
imp 10344 89
imp 10343 10345
imp 5558 89
imp 10237 10347
imp 10348 89
imp 10229 10349
imp 10349 10229
imp 10351 89
imp 10350 10352
imp 10353 89
* 1916 127
= 59 10355
imp 10356 89
all 10357
imp 10358 89
imp 10359 1427
all 10360
imp 2124 1427
all 10362
imp 10363 1889
imp 10364 89
imp 10361 10365
imp 10365 10361
imp 10367 89
imp 10366 10368
imp 10369 89
all 10370
spec 1898 591 2679
spec 10371 755 10372
spec 10354 142 10373
mp 10344 2679 2679
intro 10375
intro 10376
mp 10346 10374 10377
intro 10378
dne 10379
mp 7140 2679 2679
mp 5331 10381 2679
intro 10382
mp 10342 10380 10383
mp 10006 10340 10384
subst 1472 17 208 10385 8118
= 10333 1
+ 208 5
+ 6 17
= 1 10389
= 10389 1
+ 298 5
spec 8271 5 9339
= 10389 42
refl 10388
law 10395
subst 10394 208 298 6468 10396
subst 10391 10392 8359 10393 10397
subst 10390 10388 8359 10398 10396
+ 13 51
+ 5915 51
= 10401 1
+ 1 5688
spec 7604 5 7606
+ 1 5720
+ 5 5724
= 10406 8
refl 10405
law 10408
subst 10407 5720 5688 5723 10409
+ 5915 1
= 10411 31
spec 22 5 7617
spec 10412 51 10413
subst 10402 10405 10403 10410 10414
subst 10402 10403 8359 10404 10415
= 1 10401
+ 13 0
s 10418
+ 5915 0
s 10420
= 10421 208
add0 13
law 10423
refl 10419
law 10425
subst 10422 10418 13 10424 10426
addS 13 0
law 10428
subst 10402 10419 10332 10427 10429
refl 10400
law 10431
subst 10417 10400 10332 10430 10432
subst 10387 10400 8359 10416 10433
subst 10387 8359 10388 10399 10434
subst 10334 208 17 10386 10435
= 400 9978
imp 10437 89
all 10438
imp 10439 89
+ 9983 394
= 17 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10440 10446
imp 10447 89
imp 10448 89
imp 9975 10449
imp 10450 89
imp 10451 89
imp 571 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10289 10460
imp 10287 10461
imp 10309 1218
imp 10463 89
imp 10464 89
imp 571 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 1292 10473
imp 10306 10474
all 10475
spec 1233 755 2679
spec 10476 142 10477
spec 10462 13 10478
mp 9967 10479 2679
mp 5331 10480 2679
subst 10003 10332 18 10436 10481
mp 9943 2679 10482
intro 10483
mp 5333 10331 10484
intro 10485
dne 10486
intro 10487
imp 7113 4803
imp 10489 89
imp 10490 89
imp 571 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
= 1968 3806
imp 10500 89
all 10501
imp 10502 89
+ 3811 1966
= 17 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
imp 10511 89
imp 10263 10512
imp 10513 89
imp 10514 89
imp 571 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10499 10523
imp 10053 10524
imp 3791 7162
all 10526
all 10527
imp 10528 10276
imp 10529 89
imp 10530 89
imp 571 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 3861 7162
all 10540
all 10541
= 1968 3880
imp 10543 89
all 10544
imp 10545 89
+ 3885 1966
= 17 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10546 10552
imp 10553 89
imp 10554 89
imp 10542 10555
imp 10556 89
imp 10557 89
imp 571 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10539 10566
imp 10105 10567
all 10568
spec 10569 1 2679
spec 10525 5 10570
mp 9895 10571 2679
mp 7086 10572 2679
mp 9967 10488 10573
mp 9943 2679 10574
intro 10575
gen 10576
mp 9897 9916 10577
intro 10578
dne 10579
intro 10580
intro 10581
gen 10582
gen 10583
intro 10584
intro 10585
gen 10586
gen 10587
gen 10588
gen 10589
mp 2251 9881 10590
intro 10591
= 480 8515
imp 10593 89
all 10594
imp 10595 89
+ 8520 127
= 17 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10596 10602
imp 10603 89
imp 10604 89
imp 8512 10605
imp 10606 89
imp 10607 89
imp 571 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 4241 89
all 10619
imp 10620 89
spec 1238 1686 2679
spec 10621 161 10622
s 2252
= 184 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 2133
all 10629
all 10630
s 8513
* 10632 5
s 10633
= 9919 10634
imp 10635 89
all 10636
imp 10637 89
* 1 10634
+ 10639 9917
= 17 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10638 10645
imp 10646 89
imp 10647 89
imp 10631 10648
imp 10649 89
imp 10650 89
imp 571 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 5282 4803
imp 10660 89
imp 10661 89
imp 571 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 7470 89
all 10673
imp 10674 89
spec 1238 142 2679
spec 10675 127 10676
s 8436
= 184 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 3800
all 10683
all 10684
+ 591 755
s 10686
+ 10687 1
s 1997
* 10689 5
s 10690
= 10688 10691
imp 10692 89
all 10693
imp 10694 89
* 1 10691
+ 10696 10686
= 17 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10695 10702
imp 10703 89
imp 10704 89
imp 10685 10705
imp 10706 89
imp 10707 89
imp 571 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
= 184 8436
imp 10717 89
all 10718
imp 10719 89
imp 10720 3800
all 10721
all 10722
* 1997 5
s 10724
= 1968 10725
imp 10726 89
all 10727
imp 10728 89
* 1 10725
+ 10730 1966
= 17 10731
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10729 10736
imp 10737 89
imp 10738 89
imp 10723 10739
imp 10740 89
imp 10741 89
imp 571 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
* 2952 1916
s 10751
= 184 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 3874
all 10757
all 10758
s 10624
* 10760 5
s 10761
= 480 10762
imp 10763 89
all 10764
imp 10765 89
* 1 10762
+ 10767 127
= 17 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 10766 10773
imp 10774 89
imp 10775 89
imp 10759 10776
imp 10777 89
imp 10778 89
imp 571 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
= 18 5694
= 59 2261
imp 10789 89
all 10790
imp 10791 89
imp 10792 259
imp 5040 10793
all 10794
imp 10795 89
= 127 6
imp 10795 10797
imp 10796 1701
imp 10799 89
imp 10798 10800
imp 10682 3321
all 10802
all 10803
= 3572 10691
imp 10805 89
all 10806
imp 10807 89
+ 10696 591
= 17 10809
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 10808 10814
imp 10815 89
imp 10816 89
imp 10804 10817
imp 10818 89
imp 10819 89
imp 571 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10720 3321
all 10829
all 10830
= 435 10725
imp 10832 89
all 10833
imp 10834 89
+ 10730 142
= 17 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10835 10841
imp 10842 89
imp 10843 89
imp 10831 10844
imp 10845 89
imp 10846 89
imp 571 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
= 184 10751
imp 10856 89
all 10857
imp 10858 89
imp 10859 3416
all 10860
all 10861
* 10624 5
s 10863
= 2970 10864
imp 10865 89
all 10866
imp 10867 89
* 1 10864
+ 10869 755
= 17 10870
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 10868 10875
imp 10876 89
imp 10877 89
imp 10862 10878
imp 10879 89
imp 10880 89
imp 571 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10756 3416
all 10890
all 10891
imp 10892 10776
imp 10893 89
imp 10894 89
imp 571 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
= 59 1911
imp 10904 89
all 10905
imp 10906 89
imp 10907 259
imp 2533 10908
all 10909
imp 10910 5680
imp 10910 89
imp 10912 515
imp 10913 89
imp 10911 10914
imp 10915 89
imp 10903 10916
imp 10889 10917
* 3028 2076
= 184 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 10091
all 10924
all 10925
* 10678 5
s 10927
= 435 10928
imp 10929 89
all 10930
imp 10931 89
* 1 10928
+ 10933 142
= 17 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10932 10939
imp 10940 89
imp 10941 89
imp 10926 10942
imp 10943 89
imp 10944 89
imp 571 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
s 10919
= 184 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 10091
all 10959
all 10960
s 10678
* 10962 5
s 10963
= 480 10964
imp 10965 89
all 10966
imp 10967 89
* 1 10964
+ 10969 127
= 17 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10968 10975
imp 10976 89
imp 10977 89
imp 10961 10978
imp 10979 89
imp 10980 89
imp 571 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 2727 259
imp 1921 10990
all 10991
imp 10992 1415
imp 10992 89
imp 10994 261
imp 10995 89
imp 10993 10996
imp 10997 89
imp 10989 10998
imp 10953 10999
all 11000
spec 10207 3634 10208
spec 11001 5 11002
spec 10918 127 11003
mp 10855 11004 2679
mp 10828 11005 2679
mp 10799 2679 2679
intro 11007
intro 11008
mp 10801 11006 11009
intro 11010
dne 11011
= 3271 1934
imp 11013 89
all 11014
imp 11015 89
= 591 51
= 51 591
= 51 1
imp 11019 89
imp 254 11020
spec 204 51 2679
spec 11021 591 11022
mp 3280 2679 2679
intro 11024
intro 11025
mp 3286 2679 11026
intro 11027
dne 11028
mp 3280 11023 11029
subst 3281 591 51 2679 3565
mp 11018 11030 11031
intro 11032
= 3271 901
imp 11034 89
all 11035
imp 11036 89
imp 1137 10793
= 3271 2832
imp 11039 89
all 11040
imp 11041 89
= 3299 2524
imp 11043 89
all 11044
imp 11045 89
imp 10229 10237
imp 11046 11047
= 3394 17
imp 11049 89
all 11050
imp 11051 89
imp 1429 10363
imp 11052 11053
all 11054
spec 1435 591 2679
spec 11055 2546 11056
spec 11048 3634 11057
= 2546 2546
spec 11040 755 2679
mp 11059 11060 10248
intro 11061
mp 11042 11058 11062
mp 10795 11063 2679
spec 11038 591 11064
spec 92 591 2679
mp 11037 11065 11066
mp 11016 11067 2679
mp 11017 11033 11068
intro 11069
= 3634 3634
spec 11014 142 2679
refl 3634
law 11073
mp 11071 11072 11074
intro 11075
mp 11016 11070 11076
intro 11077
mp 10796 11012 11078
subst 2502 127 5 11079 8226
= 18 25
imp 5331 10008
imp 5333 1702
imp 11083 89
imp 11082 11084
imp 5300 10028
imp 11086 89
imp 11087 89
imp 571 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 10263 4569
imp 11097 89
imp 11098 89
imp 571 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 10289 1415
imp 10290 261
imp 11109 89
imp 11108 11110
imp 11111 89
imp 10003 11112
imp 11107 11113
imp 10542 3894
imp 11115 89
imp 11116 89
imp 571 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 10110 7162
all 11126
all 11127
imp 11128 10130
imp 11129 89
imp 11130 89
imp 571 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 1290 10142
all 11140
imp 11141 1415
imp 11141 89
imp 11143 261
imp 11144 89
imp 11142 11145
imp 11146 89
imp 11139 11147
imp 11125 11148
all 11149
= 59 3111
imp 11151 89
all 11152
imp 11153 89
imp 11154 596
all 11155
imp 11156 616
imp 11156 89
imp 11158 630
imp 11159 89
imp 11157 11160
imp 11161 89
imp 590 11162
imp 1286 11163
all 11164
all 11165
imp 11166 1361
imp 11167 89
imp 11168 89
imp 571 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 1383 11163
all 11178
all 11179
imp 11180 1403
imp 11181 89
imp 11182 89
imp 571 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 2124 1330
all 11192
imp 11193 1415
imp 11193 89
imp 11195 261
imp 11196 89
imp 11194 11197
imp 11198 89
imp 11191 11199
imp 11177 11200
all 11201
all 11202
spec 1425 755 2679
spec 11203 142 11204
spec 11150 1 11205
spec 11114 17 11206
mp 10670 11207 2679
mp 11096 11208 2679
mp 11083 2679 2679
intro 11210
intro 11211
mp 11085 11209 11212
intro 11213
dne 11214
mp 5333 11215 2679
subst 1472 17 1 11216 8118
subst 11081 1 17 11217 8092
subst 10788 5 127 11080 11218
imp 1243 10793
all 11220
imp 11221 89
imp 10859 3874
all 11223
all 11224
= 480 10864
imp 11226 89
all 11227
imp 11228 89
+ 10869 127
= 17 11230
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 11229 11235
imp 11236 89
imp 11237 89
imp 11225 11238
imp 11239 89
imp 11240 89
imp 571 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 1137 10908
all 11250
imp 11251 89
imp 11252 10787
imp 11249 11253
spec 10323 3634 10324
spec 11254 8 11255
mp 10750 11256 2679
imp 595 10068
all 11258
imp 258 10068
all 11260
imp 5460 11261
spec 1440 142 2679
spec 11262 755 11263
imp 10792 10068
all 11265
= 1559 1934
imp 11267 89
all 11268
imp 11269 89
= 2882 2261
imp 11271 89
all 11272
imp 11273 89
imp 10907 1427
all 11275
imp 11276 5460
imp 11274 11277
spec 5592 3634 5593
spec 11278 755 11279
= 3621 3634
spec 11268 591 2679
= 1 1934
subst 11283 3634 3621 3639 11074
mp 11281 11282 11284
intro 11285
mp 11270 11280 11286
imp 258 10142
all 11288
imp 5558 11289
spec 1440 755 2679
spec 11290 3634 11291
mp 11221 11292 2679
mp 11266 11287 11293
mp 11259 11264 11294
mp 5331 2679 11295
intro 11296
mp 11222 11257 11297
subst 10787 8 2365 11219 11298
mp 10716 2679 11299
intro 11300
s 18
= 11302 5694
= 11302 25
mp 11082 2679 2679
intro 11305
intro 11306
mp 11085 11209 11307
intro 11308
dne 11309
mp 5331 11310 2679
subst 1472 17 208 11311 8118
= 11302 1
+ 5 208
+ 17 6
= 1 11315
= 11315 1
= 11315 25
refl 11314
law 11319
subst 11318 208 298 6468 11320
subst 11317 7602 8359 8404 11321
subst 11316 11314 8359 11322 11320
= 11302 208
refl 9
law 11325
subst 11324 8 13 8396 11326
subst 11313 10332 10400 10433 11327
subst 11313 10400 8359 10416 11328
subst 11313 8359 11314 11323 11329
subst 11304 208 17 11312 11330
subst 11303 5 127 11080 11331
= 400 10762
imp 11333 89
all 11334
imp 11335 89
+ 10767 394
= 17 11337
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
imp 11336 11342
imp 11343 89
imp 11344 89
imp 10759 11345
imp 11346 89
imp 11347 89
imp 571 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11251 11356
imp 11249 11357
spec 10476 3634 10477
spec 11358 8 11359
mp 10750 11360 2679
imp 258 10908
all 11362
imp 11276 11363
spec 1440 3634 2679
spec 11364 755 11365
imp 11259 89
imp 10289 11367
imp 11368 89
imp 11266 11369
imp 11369 11266
imp 11371 89
imp 11370 11372
imp 5460 89
imp 10237 11374
imp 11375 89
imp 11276 11376
imp 11376 11276
imp 11378 89
imp 11377 11379
imp 11380 89
spec 10371 142 10372
spec 11381 755 11382
mp 11371 2679 2679
intro 11384
intro 11385
mp 11373 11383 11386
intro 11387
dne 11388
= 3299 901
imp 11390 89
all 11391
imp 11392 89
mp 3295 2679 2679
intro 11394
intro 11395
mp 3297 2679 11396
intro 11397
dne 11398
spec 3294 1 11399
mp 1137 11400 2679
mp 260 11401 2679
subst 1137 1 901 11402 2679
mp 11393 2679 11403
intro 11404
dne 11405
intro 11406
intro 11407
gen 11408
mp 10289 2679 11409
spec 11290 142 11291
mp 5331 11411 2679
mp 11259 11410 11412
intro 11413
mp 11369 11389 11414
mp 11266 11366 11415
mp 11221 11361 11416
subst 10787 9 2365 11332 11417
mp 10716 2679 11418
intro 11419
mp 5333 11301 11420
intro 11421
dne 11422
intro 11423
= 2418 10864
imp 11425 89
all 11426
imp 11427 89
+ 10869 2416
= 17 11429
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 11428 11434
imp 11435 89
imp 11436 89
imp 11225 11437
imp 11438 89
imp 11439 89
imp 571 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 10287 11448
imp 10889 11449
= 480 3880
imp 11451 89
all 11452
imp 11453 89
+ 3885 127
= 17 11455
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11454 11460
imp 11461 89
imp 11462 89
imp 10542 11463
imp 11464 89
imp 11465 89
imp 571 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 10923 7162
all 11475
all 11476
= 1968 10928
imp 11478 89
all 11479
imp 11480 89
+ 10933 1966
= 17 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11481 11487
imp 11488 89
imp 11489 89
imp 11477 11490
imp 11491 89
imp 11492 89
imp 571 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11474 11501
imp 10953 11502
all 11503
spec 11504 5 2679
spec 11450 1 11505
mp 10855 11506 2679
mp 10670 11507 2679
mp 10750 11424 11508
mp 10716 2679 11509
intro 11510
gen 11511
mp 10672 10677 11512
intro 11513
dne 11514
mp 10659 2679 11515
intro 11516
gen 11517
mp 10618 10623 11518
intro 11519
dne 11520
intro 11521
intro 11522
gen 11523
gen 11524
intro 11525
intro 11526
intro 11527
gen 11528
gen 11529
gen 11530
mp 2069 10592 11531
intro 11532
= 330 739
imp 11534 89
all 11535
imp 11536 89
= 1592 1686
imp 11538 89
all 11539
imp 11540 89
= 59 2883
imp 11542 89
all 11543
imp 11544 89
imp 11545 1427
all 11546
imp 759 1427
all 11548
imp 11547 11549
imp 11541 11550
imp 1429 5456
imp 4518 11552
all 11553
spec 1435 17 2679
spec 11554 69 11555
spec 11551 1 11556
= 69 69
spec 11535 5 2679
refl 69
law 11560
mp 11558 11559 11561
intro 11562
mp 11537 11557 11563
mp 1888 11564 2679
mp 1431 2679 11565
= 70 739
imp 11567 89
all 11568
imp 11569 89
= 330 1686
imp 11571 89
all 11572
imp 11573 89
imp 11547 1431
imp 11574 11575
imp 1429 11549
imp 3731 11577
all 11578
spec 1435 5 2679
spec 11579 69 11580
spec 11576 1 11581
= 3103 69
spec 11568 17 2679
= 1 739
spec 8974 5 8975
subst 11585 69 3103 11586 11561
mp 11583 11584 11587
intro 11588
mp 11570 11582 11589
mp 1888 11590 2679
mp 1429 11566 11591
intro 11592
intro 11593
mp 1892 2679 11594
imp 1886 510
imp 510 1886
imp 11597 89
imp 11596 11598
imp 258 5269
all 11600
imp 258 5329
all 11602
imp 11545 880
imp 880 11545
imp 11605 89
imp 11604 11606
imp 11607 89
imp 11603 11608
* 591 17
= 59 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 258
imp 258 11614
imp 11616 89
imp 11615 11617
imp 11618 89
imp 11261 11619
all 11620
spec 1881 127 2679
spec 11621 17 11622
spec 11609 1 11623
imp 510 5269
all 11625
= 70 127
imp 11627 89
all 11628
imp 11629 89
imp 1431 1429
imp 11630 11631
spec 1435 1 2679
spec 1434 5 11633
spec 11632 127 11634
mp 258 11635 2679
imp 5456 11603
spec 1440 127 2679
spec 11637 5 11638
mp 2071 11639 2679
mp 11626 11636 11640
mp 11601 11624 11641
mp 11596 2679 2679
intro 11643
intro 11644
mp 11599 11642 11645
intro 11646
dne 11647
mp 1886 11648 2679
mp 510 7792 11649
mp 258 11650 2679
intro 11651
intro 11652
gen 11653
intro 11654
mp 1429 2679 2679
intro 11656
intro 11657
mp 1890 2679 11658
intro 11659
dne 11660
mp 1429 11655 11661
intro 11662
mp 1431 2679 2679
intro 11664
intro 11665
mp 1890 2679 11666
intro 11667
dne 11668
mp 1431 11663 11669
intro 11670
mp 1891 11671 2679
intro 11672
mp 1893 11595 11673
intro 11674
gen 11675
gen 11676
gen 11677
mp 1899 11533 11678
intro 11679
imp 1827 258
imp 258 1827
imp 11682 89
imp 11681 11683
= 59 2462
imp 11685 89
all 11686
imp 11687 89
imp 11688 510
imp 510 11688
imp 11690 89
imp 11689 11691
imp 11692 89
imp 11601 11693
= 59 161
imp 11695 89
all 11696
imp 11697 89
imp 11698 880
imp 880 11698
imp 11700 89
imp 11699 11701
imp 11702 89
imp 1438 11703
all 11704
spec 1870 5 2679
spec 11705 17 11706
spec 11694 1 11707
mp 1873 11708 2679
mp 11681 2679 2679
intro 11710
intro 11711
mp 11684 11709 11712
intro 11713
dne 11714
subst 291 69 3103 11586 2679
mp 1827 11715 11716
intro 11717
mp 1874 2679 11718
= 70 163
imp 11720 89
all 11721
imp 11722 89
imp 11630 11723
spec 671 1 2679
spec 670 5 11725
spec 11724 17 11726
mp 258 11727 2679
subst 291 3103 69 11587 11728
intro 11729
mp 1875 11719 11730
intro 11731
intro 11732
gen 11733
gen 11734
gen 11735
mp 1882 11680 11736
intro 11737
* 17 51
spec 53 17 2679
= 59 163
imp 11741 89
all 11742
imp 11743 89
imp 510 1846
imp 258 11745
all 11746
imp 11747 89
imp 1842 11748
imp 11749 89
imp 11750 89
imp 97 11751
imp 11752 89
= 55 127
imp 11754 89
all 11755
imp 11756 89
imp 880 1846
imp 510 11758
all 11759
imp 11760 89
imp 11757 11761
imp 11762 89
imp 11763 89
imp 1842 11764
imp 11765 89
* 142 51
= 59 11767
imp 11768 89
all 11769
imp 11770 89
imp 1886 11771
imp 11698 11772
imp 11766 11773
= 55 142
imp 11775 89
all 11776
imp 11777 89
imp 759 1846
imp 880 11779
all 11780
imp 11781 89
imp 11778 11782
imp 11783 89
imp 11784 89
imp 11757 11785
imp 11786 89
= 59 11739
imp 11788 89
all 11789
imp 11790 89
imp 1822 11791
imp 1827 11792
imp 11787 11793
all 11794
imp 595 880
imp 759 11796
all 11797
imp 11798 89
imp 1799 11799
imp 11800 89
imp 11801 89
imp 1803 11802
imp 11803 89
imp 1817 1827
imp 1822 11805
imp 11804 11806
all 11807
all 11808
spec 1834 1 2679
spec 1833 5 11810
spec 11809 51 11811
spec 11795 17 11812
spec 11774 1 11813
spec 1857 1 2679
spec 1856 5 11815
mp 1438 11816 2679
mp 11753 11814 11817
= 3724 70
spec 11742 17 2679
= 1 163
refl 70
law 11822
subst 11821 70 3724 8976 11823
mp 11819 11820 11824
intro 11825
mp 11744 11818 11826
mp 1862 11827 2679
subst 291 11739 17 11740 11828
intro 11829
mp 1863 2679 11830
= 70 1590
imp 11832 89
all 11833
imp 11834 89
imp 7774 11835
spec 670 17 11725
spec 11836 5 11837
mp 510 11838 2679
intro 11839
mp 1864 11831 11840
intro 11841
intro 11842
gen 11843
gen 11844
gen 11845
mp 1871 11738 11846
intro 11847
spec 97 5 2679
mp 1842 2679 11849
spec 97 1 2679
mp 97 2679 11851
spec 1837 1 2679
spec 1836 51 11853
mp 258 7793 2679
mp 259 11854 11855
intro 11856
intro 11857
gen 11858
mp 1849 11852 11859
intro 11860
mp 1852 11850 11861
intro 11862
intro 11863
gen 11864
gen 11865
mp 1858 11848 11866
intro 11867
subst 338 5 1 2679 4880
intro 11869
gen 11870
gen 11871
mp 1838 11868 11872
intro 11873
= 59 6189
imp 11875 89
all 11876
imp 11877 89
= 59 2465
imp 11879 89
all 11880
imp 11881 89
* 142 901
= 59 11883
imp 11884 89
all 11885
imp 11886 89
= 59 3621
imp 11888 89
all 11889
imp 11890 89
imp 11891 258
imp 11887 11892
all 11893
imp 11894 89
imp 11882 11895
imp 11896 89
imp 11897 89
imp 11878 11898
imp 11899 89
imp 11900 89
all 11901
= 59 6181
imp 11903 89
all 11904
imp 11905 89
imp 11906 1509
all 11907
imp 11908 89
imp 258 11909
imp 11910 89
imp 11911 89
imp 11887 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
* 5 142
spec 1779 11918 2679
spec 11917 6425 11919
= 70 2462
imp 11921 89
all 11922
imp 11923 89
= 330 2465
imp 11925 89
all 11926
imp 11927 89
= 330 6189
imp 11929 89
all 11930
imp 11931 89
mp 11897 2679 2679
intro 11933
intro 11934
mp 11899 2679 11935
intro 11936
dne 11937
mp 11894 2679 2679
intro 11939
intro 11940
mp 11896 11938 11941
intro 11942
dne 11943
spec 11893 17 11944
= 1813 1813
spec 11930 755 2679
refl 1813
law 11948
mp 11946 11947 11949
intro 11950
mp 11932 11945 11951
= 1818 1818
spec 11926 142 2679
refl 1818
law 11955
mp 11953 11954 11956
intro 11957
mp 11928 11952 11958
= 330 3047
imp 11960 89
all 11961
imp 11962 89
= 70 3047
imp 11964 89
all 11965
imp 11966 89
imp 338 4007
imp 1617 11968
imp 291 2946
imp 4518 11970
all 11971
spec 342 17 2679
spec 11972 5 11973
spec 11969 2462 11974
= 330 3621
imp 11976 89
all 11977
imp 11978 89
= 330 11883
imp 11980 89
all 11981
imp 11982 89
= 59 2454
imp 11984 89
all 11985
imp 11986 89
imp 11987 510
imp 11906 11988
= 70 3621
imp 11990 89
all 11991
imp 11992 89
all 11989
imp 11994 89
imp 11993 11995
= 70 11883
imp 11997 89
all 11998
imp 11999 89
imp 11996 89
imp 12001 89
imp 12000 12002
mp 12001 2679 2679
intro 12004
intro 12005
mp 12003 2679 12006
intro 12007
dne 12008
mp 11994 2679 2679
intro 12010
intro 12011
mp 11996 12009 12012
intro 12013
dne 12014
spec 11989 17 12015
mp 11983 12016 2679
mp 11979 12017 2679
mp 334 11975 12018
= 59 3603
imp 12020 89
all 12021
imp 12022 89
* 7826 1
= 12024 1557
imp 12025 89
all 12026
imp 12027 89
imp 291 12028
* 11610 1
= 12030 3626
imp 12031 89
all 12032
imp 12033 89
imp 291 12034
all 12035
spec 1788 127 2679
spec 12036 1 12037
spec 12029 142 12038
imp 1243 595
imp 1137 12040
= 1559 591
imp 12042 89
all 12043
imp 12044 89
all 12041
imp 12046 89
imp 12045 12047
= 1559 901
imp 12049 89
all 12050
imp 12051 89
imp 12048 89
imp 12053 89
imp 12052 12054
mp 12053 2679 2679
intro 12056
intro 12057
mp 12055 2679 12058
intro 12059
dne 12060
mp 12046 2679 2679
intro 12062
intro 12063
mp 12048 12061 12064
intro 12065
dne 12066
spec 12041 1 12067
* 1590 1
= 12069 11883
imp 12070 89
all 12071
imp 12072 89
imp 1739 89
= 142 0
imp 12075 89
imp 12028 291
imp 12076 12077
imp 12034 291
imp 2893 12079
all 12080
spec 1794 127 2679
spec 12081 1 12082
spec 12078 591 12083
mp 12074 12084 2679
= 1 1590
refl 330
law 12087
subst 12086 330 5 2679 12088
mp 12000 2679 2679
intro 12090
intro 12091
mp 12003 2679 12092
intro 12093
dne 12094
subst 11906 5 330 12089 12095
mp 12073 12085 12096
mp 1243 12068 12097
= 12069 3621
imp 12099 89
all 12100
imp 12101 89
spec 12078 755 12083
mp 12074 12103 2679
mp 11993 2679 2679
intro 12105
intro 12106
mp 11996 12009 12107
intro 12108
dne 12109
subst 11987 5 330 12089 12110
mp 12102 12104 12111
mp 595 12098 12112
mp 759 12039 12113
subst 12023 330 5 2679 12114
mp 11967 12019 12115
mp 11963 2679 12116
intro 12117
gen 12118
mp 337 11959 12119
intro 12120
dne 12121
mp 11924 2679 12122
intro 12123
gen 12124
mp 11902 11920 12125
intro 12126
dne 12127
mp 1827 2679 12128
intro 12129
= 1 1823
= 5676 0
subst 515 5 0 2679 5395
subst 12132 0 5 12133 4898
refl 3103
law 12135
subst 12131 3103 0 12134 12136
spec 102 1 2679
subst 291 0 3103 12137 12138
mp 1827 2679 12139
intro 12140
mp 293 12130 12141
intro 12142
dne 12143
intro 12144
intro 12145
intro 12146
gen 12147
gen 12148
gen 12149
gen 12150
gen 12151
mp 1835 11874 12152
intro 12153
spec 332 1 2679
= 142 208
imp 12156 89
all 12157
spec 213 127 2679
mp 12074 12159 2679
= 163 17
* 163 208
= 12162 235
* 161 208
* 127 208
= 12164 12165
= 161 127
imp 12166 12167
* 4438 208
= 12169 236
= 4438 5
imp 12170 12171
all 12172
spec 244 163 2679
spec 12173 17 12174
spec 12168 1 12175
* 161 1
= 12177 330
* 161 755
= 12179 1
* 1686 5
* 2883 17
= 12182 1
spec 4456 17 4457
subst 12183 161 1818 12184 2679
* 5 2462
= 1 12182
* 2462 5
* 3047 17
= 12189 1
* 127 11918
* 142 1813
= 12192 1
* 6425 142
* 1818 1
* 17 1592
= 12195 12196
* 163 1
* 127 59
= 12198 12199
all 12200
spec 86 5 2679
spec 12201 127 12202
spec 12197 142 12203
* 163 142
= 12179 3715
refl 12205
law 12207
subst 12206 163 6425 9373 12208
= 1 12179
* 142 70
= 12177 12211
spec 4434 5 4435
spec 12212 142 12213
subst 12210 12205 12191 12214 12208
subst 12193 12205 12194 12209 12215
subst 12193 12194 12186 12204 12216
* 127 1590
* 142 7826
= 12219 1592
spec 4456 5 4457
refl 12218
law 12222
subst 12220 1590 11918 12221 12223
spec 4471 5 4472
subst 12190 12218 12191 12224 12225
subst 12190 12191 12186 12217 12226
= 12182 3724
refl 12181
law 12229
subst 12228 1686 2462 4458 12230
subst 12183 12188 12186 12227 12231
subst 12187 12181 12186 12232 12230
subst 12180 12194 12186 12204 12209
subst 12180 12186 12181 12233 12234
subst 12180 12181 1818 12185 12235
subst 12178 142 208 2679 12236
mp 12163 12176 12237
mp 12161 2679 12238
intro 12239
gen 12240
mp 12158 12160 12241
intro 12242
dne 12243
mp 288 12155 12244
intro 12245
mp 334 2679 12246
intro 12247
gen 12248
mp 1784 2679 12249
intro 12250
dne 12251
intro 12252
intro 12253
gen 12254
gen 12255
gen 12256
mp 1795 12154 12257
intro 12258
* 1686 1
= 12260 161
imp 12261 89
all 12262
imp 12263 89
spec 12262 1 2679
= 12181 1
* 127 70
* 142 163
= 12268 1592
refl 12267
law 12270
subst 12269 70 5 2679 12271
* 1 1823
= 1 12268
= 12268 1
* 127 3724
* 142 6425
= 12277 1
* 1 739
* 5 1686
= 12280 59
spec 9371 17 9372
refl 12279
law 12283
subst 12281 739 1823 12282 12284
* 5676 17
* 11918 1
* 5 1592
= 12287 12288
spec 86 1 2679
spec 85 127 12290
spec 12289 17 12291
* 330 17
* 1590 127
= 12294 5676
spec 9371 1 9372
refl 12293
law 12297
subst 12295 330 5676 12296 12298
= 1 12294
* 142 59
= 12069 12301
spec 4434 1 4435
spec 12302 17 12303
subst 12300 12293 12276 12304 12298
subst 12278 12293 12286 12299 12305
subst 12278 12286 12279 12292 12306
subst 12278 12279 12273 12285 12307
subst 12269 70 3724 8976 12271
subst 12275 12276 12273 12308 12309
subst 12274 12267 12273 12310 12271
* 1823 1
= 12188 1
* 17 5676
= 12191 1
* 3724 127
* 6425 1
* 5 330
= 12317 12318
spec 85 17 12290
spec 12319 127 12320
* 70 127
= 12205 4496
refl 12322
law 12324
subst 12323 70 3724 8976 12325
= 1 12205
all 12302
spec 86 17 2679
spec 12328 1 12329
spec 12200 127 12330
subst 12327 12322 12314 12331 12325
subst 12315 12322 12316 12326 12332
subst 12315 12316 12273 12321 12333
* 17 330
= 12218 330
refl 12335
law 12337
subst 12336 330 5676 12296 12338
* 2462 1
* 127 1592
= 12340 12341
spec 12328 127 12329
spec 12342 1 12343
subst 12313 12335 12314 12339 12344
subst 12313 12314 12273 12334 12345
= 12181 64
refl 1781
law 12348
subst 12347 739 1823 12282 12349
subst 12266 12312 12273 12346 12350
subst 12266 12273 12267 12311 12351
subst 12266 12267 163 12272 12352
mp 1782 12265 12353
intro 12354
mp 12264 2679 12355
intro 12356
gen 12357
mp 290 2679 12358
intro 12359
dne 12360
intro 12361
gen 12362
gen 12363
gen 12364
mp 1789 12259 12365
intro 12366
= 25 17
imp 12368 89
all 12369
imp 12370 89
= 128 127
imp 12372 89
all 12373
imp 12374 89
imp 759 1509
all 12376
imp 12377 89
imp 258 12378
imp 12379 89
imp 12380 89
imp 880 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12375 12386
= 25 142
imp 12388 89
all 12389
imp 12390 89
imp 12391 1774
all 12392
spec 1777 5 2679
spec 12393 5 12394
spec 12387 1 12395
spec 107 5 2679
mp 12371 12396 12397
gen 12398
gen 12399
mp 1780 12367 12400
intro 12401
= 25 394
imp 12403 89
all 12404
imp 12405 89
imp 12406 1774
all 12407
all 12408
imp 1777 12409
all 12410
= 25 0
imp 12412 89
all 12413
imp 12414 89
imp 12415 1774
all 12416
all 12417
ind 1777
imp 510 1447
all 12420
imp 12421 89
imp 92 12422
imp 12423 89
imp 12424 89
imp 258 12425
imp 12426 89
spec 1772 1 2679
= 70 17
imp 12429 89
all 12430
imp 12431 89
imp 510 510
imp 258 12433
all 12434
imp 12435 89
imp 12432 12436
imp 12437 89
imp 12438 89
imp 291 12439
imp 12440 89
spec 1445 5 2679
mp 12415 12442 2679
subst 515 5 0 12443 5395
spec 1455 1 2679
subst 12441 0 5 12444 12445
mp 12427 12428 12446
intro 12447
intro 12448
gen 12449
gen 12450
mp 12418 12419 12451
imp 1471 261
= 1474 17
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
imp 806 12458
imp 12459 89
imp 876 12460
imp 12461 89
imp 12453 12462
imp 12463 89
imp 12464 89
all 12465
spec 1507 1 2679
spec 1506 5 12467
imp 1765 89
all 12469
imp 12470 89
imp 1643 89
all 12472
= 25 755
imp 12474 89
all 12475
imp 12476 89
imp 12477 1774
= 25 591
imp 12479 89
all 12480
imp 12481 89
imp 12482 1774
all 12483
spec 12484 1 2679
spec 12478 17 12485
= 7 434
imp 12487 89
all 12488
imp 12489 89
spec 247 1 2679
spec 246 127 12491
= 128 434
imp 12493 89
all 12494
imp 12495 89
imp 1012 201
imp 1745 12497
spec 2709 17 2710
spec 12498 394 12499
mp 12461 2679 2679
intro 12501
intro 12502
mp 12463 2679 12503
intro 12504
dne 12505
imp 8105 89
= 2 127
imp 12508 89
all 12509
imp 12510 89
imp 2901 302
imp 112 12512
spec 225 0 2679
spec 12513 17 12514
spec 112 17 2679
mp 12511 12515 12516
refl 0
law 12518
subst 206 0 17 2679 12519
mp 1471 2679 12520
intro 12521
mp 12507 12517 12522
mp 876 12506 12523
mp 806 2679 2679
intro 12525
intro 12526
mp 12459 12524 12527
intro 12528
dne 12529
mp 806 12500 12530
mp 12496 12531 2679
mp 12490 12492 12532
mp 754 12486 12533
imp 595 1627
all 12535
imp 12536 89
imp 880 12537
imp 12538 89
imp 12539 89
imp 759 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
spec 12543 1 2679
= 17 127
imp 12075 12547
= 298 755
imp 12549 89
all 12550
imp 12551 89
+ 1559 127
= 12553 142
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
imp 1685 12558
imp 12559 89
imp 12552 12560
imp 12561 89
imp 12548 12562
imp 12563 89
imp 595 258
imp 880 12565
all 12566
imp 12567 89
imp 759 12568
imp 12569 89
imp 12570 89
imp 510 12571
imp 12572 89
imp 12573 12542
imp 12564 12574
= 5 142
imp 2892 12576
+ 2882 17
= 12578 755
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 1059 12583
imp 12584 89
imp 2899 12585
imp 12586 89
imp 12577 12587
imp 12588 89
imp 1243 258
imp 510 12590
all 12591
imp 12592 89
imp 595 12593
imp 12594 89
imp 12595 89
imp 258 12596
imp 12597 89
imp 1243 12565
all 12599
imp 12600 89
imp 759 12601
imp 12602 89
imp 12603 89
imp 595 12604
imp 12605 89
imp 12598 12606
imp 12589 12607
all 12608
= 591 0
imp 12610 1740
= 298 901
imp 12612 89
all 12613
imp 12614 89
+ 3271 17
= 12616 127
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 1286 12621
imp 12622 89
imp 12615 12623
imp 12624 89
imp 12611 12625
imp 12626 89
imp 1137 258
imp 510 12628
all 12629
imp 12630 89
imp 1243 12631
imp 12632 89
imp 12633 89
imp 258 12634
imp 12635 89
imp 1137 1518
all 12637
imp 12638 89
imp 510 12639
imp 12640 89
imp 12641 89
imp 1243 12642
imp 12643 89
imp 12636 12644
imp 12627 12645
all 12646
all 12647
spec 1770 127 2679
spec 12648 17 12649
spec 12609 5 12650
spec 12575 1 12651
mp 1757 12652 2679
mp 1643 12653 2679
mp 1765 12546 12654
intro 12655
mp 12545 2679 12656
intro 12657
gen 12658
mp 12473 12534 12659
intro 12660
dne 12661
mp 12471 2679 12662
intro 12663
gen 12664
mp 12466 12468 12665
intro 12666
dne 12667
mp 1774 2679 12668
intro 12669
subst 12441 0 5 12133 12445
mp 12427 12428 12671
intro 12672
mp 1774 2679 12673
intro 12674
mp 293 12670 12675
intro 12676
dne 12677
intro 12678
gen 12679
gen 12680
intro 12681
gen 12682
mp 12411 12452 12683
mp 1778 12402 12684
intro 12685
imp 759 12565
all 12687
imp 12688 89
imp 759 12689
imp 12690 89
imp 12691 89
imp 880 12692
imp 12693 89
imp 12694 12542
imp 595 1509
all 12696
imp 12697 89
imp 258 12698
imp 12699 89
imp 12700 89
imp 759 12701
imp 12702 89
imp 510 12565
all 12704
imp 12705 89
imp 759 12706
imp 12707 89
imp 12708 89
imp 258 12709
imp 12710 89
imp 12703 12711
all 12712
spec 1529 17 2679
spec 12713 127 12714
spec 12695 1 12715
+ 142 1559
= 1568 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
+ 142 3626
+ 755 2882
= 12725 12726
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12573 12694
imp 12733 12734
+ 755 3691
+ 127 3271
= 12736 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
imp 759 12590
all 12745
imp 12746 89
imp 595 12747
imp 12748 89
imp 12749 89
imp 880 12750
imp 12751 89
imp 12752 12598
imp 12744 12753
all 12754
+ 142 3647
+ 127 3299
= 12756 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 880 12628
all 12765
imp 12766 89
imp 1243 12767
imp 12768 89
imp 12769 89
imp 510 12770
imp 12771 89
imp 12772 12636
imp 12764 12773
all 12774
all 12775
spec 1648 127 2679
spec 12776 5 12777
spec 12755 17 12778
spec 12735 1 12779
imp 12075 1472
+ 1559 5
= 12782 142
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 1695 12787
imp 12788 89
imp 12552 12789
imp 12790 89
imp 12781 12791
imp 12792 89
+ 17 3626
= 12794 12726
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12793 12801
imp 292 2502
= 1492 755
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 317 12808
imp 12809 89
imp 443 12810
imp 12811 89
imp 12803 12812
imp 12813 89
+ 591 330
= 1545 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
imp 12814 12822
all 12823
spec 1737 17 2679
spec 12824 127 12825
spec 12802 5 12826
mp 1757 12827 2679
mp 12724 12780 12828
mp 1643 12829 2679
mp 1635 12716 12830
intro 12831
intro 12832
gen 12833
gen 12834
gen 12835
gen 12836
mp 1771 12686 12837
intro 12838
imp 1471 206
+ 163 1
= 12841 142
imp 12842 89
imp 1654 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 876 12848
imp 12849 89
imp 12840 12850
imp 12851 89
imp 12852 89
all 12853
= 1457 755
imp 12855 89
imp 806 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 443 12861
imp 12862 89
imp 1672 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
spec 1680 17 2679
spec 12868 5 12869
+ 755 1592
= 1591 12871
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
spec 12876 1 2679
+ 5 70
+ 127 8050
= 12880 12881
spec 1729 0 2679
= 1545 1
+ 163 17
= 12885 1
* 127 0
+ 142 12887
= 1 12888
= 12888 1
add0 127
law 12891
= 12888 143
mul0 17
law 12894
refl 12881
law 12896
subst 12893 8050 0 12895 12897
subst 12890 6916 127 12892 12898
subst 12889 12881 127 12899 12897
= 5 127
imp 1471 12901
+ 330 17
= 12903 142
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 1116 12908
imp 12909 89
imp 876 12910
imp 12911 89
imp 12902 12912
imp 12913 89
imp 1739 292
= 162 755
imp 12916 89
imp 1695 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 750 12922
imp 12923 89
imp 12915 12924
imp 12925 89
imp 1739 2502
+ 1592 5
= 12928 755
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 1654 12933
imp 12934 89
imp 750 12935
imp 12936 89
imp 12927 12937
imp 12938 89
imp 12939 12842
imp 12926 12940
imp 12075 292
+ 7826 1
= 12943 591
imp 12944 89
imp 8575 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12552 12950
imp 12951 89
imp 12942 12952
imp 12953 89
imp 12075 5679
= 12782 591
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 1695 12960
imp 12961 89
imp 12552 12962
imp 12963 89
imp 12955 12964
imp 12965 89
imp 12966 1697
imp 12954 12967
all 12968
= 1655 901
imp 12970 89
imp 1654 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 876 12976
imp 12977 89
imp 1650 12978
imp 12979 89
imp 1471 2923
= 1474 901
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 806 12986
imp 12987 89
imp 876 12988
imp 12989 89
imp 12981 12990
imp 12991 89
= 1457 591
imp 12992 12993
imp 12980 12994
all 12995
all 12996
spec 1725 127 2679
spec 12997 17 12998
spec 12969 1 12999
spec 12941 5 13000
mp 12852 13001 2679
mp 12914 13002 2679
subst 12886 127 12881 12900 13003
+ 3724 5
= 1 12885
= 12885 42
refl 1492
law 13008
subst 13007 70 3724 8976 13009
subst 13006 1492 13005 13010 13009
+ 5 3724
spec 5721 3724 5722
= 1545 25
refl 12880
law 13015
subst 13014 70 3724 8976 13016
subst 12884 13012 13005 13013 13017
subst 12884 13005 1492 13011 13018
subst 12884 1492 12881 13004 13019
mp 12882 12883 13020
intro 13021
mp 1731 12879 13022
intro 13023
mp 12878 2679 13024
intro 13025
gen 13026
mp 12854 12870 13027
intro 13028
dne 13029
intro 13030
gen 13031
gen 13032
gen 13033
mp 1738 12839 13034
intro 13035
imp 1739 1471
+ 1686 1
= 13038 755
imp 13039 89
imp 1695 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 750 13045
imp 13046 89
imp 13037 13047
imp 13048 89
imp 12939 1659
imp 13049 13050
imp 750 13051
imp 12966 1700
imp 12954 13053
imp 12552 13054
all 13055
imp 12993 89
imp 806 13057
imp 13058 89
imp 12992 13059
imp 12980 13060
imp 876 13061
all 13062
all 13063
spec 1719 127 2679
spec 13064 17 13065
spec 13056 5 13066
spec 13052 1 13067
mp 876 13068 12523
mp 1666 13069 2679
mp 1485 13070 2679
mp 1458 2679 2679
intro 13072
intro 13073
mp 1460 13071 13074
intro 13075
dne 13076
mp 1458 2679 13077
intro 13078
= 828 1
mp 1473 2679 2679
intro 13081
intro 13082
mp 1484 2679 13083
intro 13084
dne 13085
mp 1471 13086 2679
= 828 13
= 739 1
= 739 3724
subst 13090 17 0 2679 11561
subst 13089 6379 0 6381 13091
refl 1457
law 13093
subst 13088 69 0 13092 13094
subst 13080 2 1 8089 13095
subst 13080 1 127 13087 13096
mp 1458 2679 13097
intro 13098
mp 1790 13079 13099
intro 13100
dne 13101
intro 13102
intro 13103
gen 13104
gen 13105
gen 13106
gen 13107
mp 1726 13036 13108
intro 13109
mp 1663 2679 2679
intro 13111
intro 13112
mp 1665 2679 13113
intro 13114
dne 13115
mp 876 13116 2679
= 828 142
imp 13118 89
imp 1745 13119
imp 13120 89
= 1746 755
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 1745 13126
imp 13127 89
imp 1685 13123
imp 13129 89
+ 2883 1
= 13131 591
imp 13132 89
imp 8575 13133
imp 13134 89
= 127 1
imp 1740 89
imp 13136 13137
+ 1686 5
= 13139 755
imp 13140 89
imp 894 13141
imp 13142 89
= 480 591
imp 13144 89
all 13145
imp 13146 89
+ 2883 17
= 13148 591
imp 13149 89
imp 13147 13150
imp 13151 89
+ 1557 1
= 13153 591
imp 13154 89
imp 8575 13155
imp 13156 89
= 142 5
imp 13158 1703
imp 13159 89
imp 13157 13160
imp 13152 13161
= 435 901
imp 13163 89
all 13164
imp 13165 89
+ 2546 127
= 13167 901
imp 13168 89
imp 13166 13169
imp 13170 89
+ 3626 1
= 13172 901
imp 13173 89
imp 8669 13174
imp 13175 89
= 755 5
imp 13136 89
imp 13177 13178
imp 13179 89
imp 13176 13180
imp 13171 13181
all 13182
= 480 1066
imp 13184 89
all 13185
imp 13186 89
+ 2832 17
= 13188 1066
imp 13189 89
imp 13187 13190
imp 13191 89
= 7 1066
imp 13193 89
all 13194
imp 13195 89
+ 3691 1
= 13197 1066
imp 13198 89
imp 13196 13199
imp 13200 89
= 591 5
imp 13202 1703
imp 13203 89
imp 13201 13204
imp 13192 13205
all 13206
all 13207
= 480 1099
imp 13209 89
all 13210
imp 13211 89
+ 4057 17
= 13213 1099
imp 13214 89
imp 13212 13215
imp 13216 89
= 7 1099
imp 13218 89
all 13219
imp 13220 89
+ 3647 1
= 13222 1099
imp 13223 89
imp 13221 13224
imp 13225 89
imp 13226 1705
imp 13217 13227
all 13228
all 13229
all 13230
= 1687 1916
imp 13232 89
imp 1685 13233
imp 13234 89
= 1696 1916
imp 13236 89
imp 1695 13237
imp 13238 89
imp 13239 1705
imp 13235 13240
all 13241
all 13242
all 13243
all 13244
spec 1712 755 2679
spec 13245 142 13246
spec 13231 127 13247
spec 13208 5 13248
spec 13183 1 13249
spec 13162 17 13250
mp 13143 13251 2679
mp 13130 13252 2679
mp 1740 2679 2679
intro 13254
intro 13255
mp 13138 13253 13256
intro 13257
dne 13258
subst 13135 5 17 13259 2679
intro 13260
mp 1685 2679 2679
mp 13122 13262 2679
intro 13263
mp 13130 13261 13264
mp 1691 2679 13265
intro 13266
gen 13267
mp 13124 2679 13268
intro 13269
dne 13270
intro 13271
mp 13125 2679 2679
intro 13273
intro 13274
mp 13127 2679 13275
intro 13276
dne 13277
mp 13125 13272 13278
intro 13279
mp 1745 2679 2679
intro 13281
intro 13282
mp 13127 2679 13283
intro 13284
dne 13285
mp 1745 13280 13286
intro 13287
imp 1739 12576
imp 750 13128
imp 13290 89
imp 13289 13291
mp 13290 2679 2679
intro 13293
intro 13294
mp 13292 2679 13295
intro 13296
dne 13297
mp 750 13298 2679
mp 13128 13288 13299
intro 13300
mp 1656 2679 2679
intro 13302
intro 13303
mp 1658 2679 13304
intro 13305
dne 13306
mp 1656 13301 13307
intro 13308
mp 1654 2679 2679
intro 13310
intro 13311
mp 1658 2679 13312
intro 13313
dne 13314
mp 1654 13309 13315
intro 13316
mp 1659 13317 2679
mp 13121 2679 13318
intro 13319
gen 13320
mp 1661 13117 13321
intro 13322
dne 13323
intro 13324
intro 13325
intro 13326
gen 13327
gen 13328
gen 13329
gen 13330
mp 1720 13110 13331
intro 13332
= 755 208
imp 13334 89
all 13335
spec 729 142 2679
= 298 394
imp 13338 89
all 13339
imp 13340 89
= 298 434
imp 13342 89
all 13343
imp 13344 89
= 435 5
imp 13346 89
all 13347
imp 13348 89
imp 13349 302
imp 13345 13350
spec 2917 183 2918
spec 13351 142 13352
imp 112 655
spec 190 0 2679
spec 13354 17 13355
mp 12511 13356 12516
mp 13341 13353 13357
intro 13262
intro 13359
mp 1690 2679 13360
intro 13361
dne 13362
mp 1685 13358 13363
mp 12552 13337 13364
= 142 17
imp 1701 89
imp 13366 13367
imp 13368 89
= 435 6
imp 13370 89
all 13371
imp 13372 89
* 208 142
+ 13374 127
= 13375 591
imp 13376 89
imp 13373 13377
imp 13378 89
+ 6424 5
= 13380 591
imp 13381 89
imp 188 13382
imp 13383 89
= 128 755
imp 13385 89
all 13386
imp 13387 89
= 7260 127
imp 13389 89
all 13390
imp 13391 89
= 8 591
imp 13393 89
all 13394
imp 13395 89
= 755 1
imp 13396 13397
imp 9751 13398
spec 229 142 2679
spec 13399 17 13400
= 480 183
imp 13402 89
all 13403
imp 13404 89
+ 6429 17
= 13406 901
+ 58 142
= 13408 901
imp 13409 754
imp 13407 13410
imp 13405 13411
= 435 394
imp 13413 89
all 13414
imp 13415 89
* 183 5
+ 13417 127
= 13418 1066
* 183 1
+ 13420 755
= 13421 1066
imp 13422 219
imp 13419 13423
imp 13416 13424
all 13425
= 2970 434
imp 13427 89
all 13428
imp 13429 89
+ 3573 142
= 13431 1099
= 964 1099
imp 13433 219
imp 13432 13434
imp 13430 13435
all 13436
all 13437
= 946 1916
= 949 1916
imp 13440 219
imp 13439 13441
imp 944 13442
all 13443
all 13444
all 13445
= 946 2076
= 949 2076
imp 13448 219
imp 13447 13449
imp 944 13450
all 13451
all 13452
all 13453
all 13454
spec 958 591 2679
spec 13455 1 13456
spec 13446 5 13457
spec 13438 127 13458
spec 13426 17 13459
spec 13412 142 13460
mp 188 13461 2679
mp 13381 13462 2679
mp 13376 13463 2679
mp 13392 13401 13464
= 2970 183
imp 13466 89
all 13467
imp 13468 89
* 6 755
+ 13470 142
= 13471 901
+ 58 17
= 13473 901
imp 13474 13396
imp 13472 13475
imp 13469 13476
= 3572 394
imp 13478 89
all 13479
imp 13480 89
+ 13417 755
= 13482 1066
+ 13420 127
= 13484 1066
imp 13485 219
imp 13483 13486
imp 13481 13487
all 13488
= 3804 434
imp 13490 89
all 13491
imp 13492 89
+ 3573 591
= 13494 1099
imp 13495 13434
imp 13493 13496
all 13497
all 13498
spec 13446 127 13457
spec 13499 5 13500
spec 13489 142 13501
spec 13477 17 13502
mp 13373 13503 2679
mp 13376 13504 2679
mp 13381 13505 2679
mp 13388 13465 13506
mp 13366 2679 13507
+ 13374 5
= 13375 13509
= 7573 42
imp 13511 13366
= 7261 13
imp 13513 13177
all 13514
spec 46 127 2679
spec 13515 5 13516
spec 13512 13374 13517
= 13471 1
= 901 1
= 13406 13473
subst 5679 142 17 13507 5685
refl 13380
law 13523
subst 13521 17 142 13522 13524
= 1 13406
subst 13526 13380 591 2679 13524
subst 13520 13380 13509 13525 13527
subst 13519 591 13509 13528 2679
mp 13510 13518 13529
mp 1701 13508 13530
intro 13531
intro 13532
mp 13381 2679 2679
intro 13534
intro 13535
mp 13383 2679 13536
intro 13537
dne 13538
mp 13381 13533 13539
intro 13540
mp 188 2679 2679
intro 13542
intro 13543
mp 13383 2679 13544
intro 13545
dne 13546
mp 188 13541 13547
intro 13548
+ 5676 17
= 13550 901
imp 13551 89
imp 2706 13552
imp 13553 89
subst 13554 755 208 2679 2679
mp 13384 13549 13555
intro 13556
mp 13376 2679 2679
intro 13558
intro 13559
mp 13378 2679 13560
intro 13561
dne 13562
mp 13376 13557 13563
intro 13564
mp 13373 2679 2679
intro 13566
intro 13567
mp 13378 2679 13568
intro 13569
dne 13570
mp 13373 13565 13571
intro 13572
= 2970 5
imp 13574 89
all 13575
imp 13576 89
+ 3715 142
= 13578 901
imp 13579 89
imp 13577 13580
imp 13581 89
subst 13582 755 208 2679 2679
mp 13379 13573 13583
mp 13369 2679 13584
intro 13585
gen 13586
mp 13336 13365 13587
intro 13588
dne 13589
intro 13590
intro 13591
gen 13592
gen 13593
gen 13594
gen 13595
gen 13596
gen 13597
mp 1713 13333 13598
intro 13599
= 1457 142
imp 13601 89
imp 806 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 302 13610
spec 1469 5 2679
spec 13611 1 13612
spec 12513 1 12514
mp 112 13614 2714
subst 206 0 1 2679 12519
mp 206 2679 13616
intro 13617
mp 2901 13615 13618
mp 302 13613 13619
imp 12854 89
imp 1739 206
imp 1700 89
all 13623
imp 13624 89
imp 750 13625
imp 13626 89
imp 13622 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
spec 13630 5 2679
imp 1659 13049
imp 1700 12954
all 13635
imp 13059 12980
all 13637
all 13638
spec 1670 127 2679
spec 13639 17 13640
spec 13636 5 13641
spec 13634 1 13642
mp 1461 13643 2679
mp 1666 13633 13644
intro 13645
mp 13632 2679 13646
intro 13647
gen 13648
mp 1463 2679 13649
intro 13650
dne 13651
mp 13621 2679 13652
intro 13653
gen 13654
mp 1466 13620 13655
intro 13656
dne 13657
mp 1679 2679 13658
intro 13659
= 0 0
imp 206 13661
+ 8049 1
= 13663 17
imp 13664 89
imp 317 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 302 13670
imp 13671 89
imp 13662 13672
imp 13673 89
spec 1677 0 2679
intro 12519
mp 13662 2679 13676
spec 2902 1 2903
mp 302 13678 2679
mp 2900 13679 4895
intro 13680
dne 13681
intro 13682
mp 13671 13677 13683
intro 13684
mp 13674 13675 13685
intro 13686
mp 1679 2679 13687
intro 13688
mp 207 13660 13689
intro 13690
dne 13691
gen 13692
gen 13693
mp 1681 13600 13694
intro 13695
= 298 183
imp 13697 89
all 13698
imp 13699 89
imp 201 302
imp 13700 13701
spec 2917 208 2918
spec 13702 17 13703
spec 13354 1 13355
mp 112 13705 2714
mp 655 13704 13706
mp 1460 2679 12527
intro 13708
dne 13709
mp 806 13707 13710
mp 876 8106 13711
mp 8105 13712 8119
intro 13713
dne 13714
intro 13715
mp 1650 2679 13716
spec 1660 1 2679
mp 1461 13718 2679
intro 13719
intro 13720
mp 1663 13717 13721
intro 13722
intro 13723
gen 13724
gen 13725
gen 13726
gen 13727
mp 1671 13696 13728
intro 13729
+ 127 69
+ 0 70
= 13731 13732
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
spec 1555 1 2679
spec 1554 5 13740
+ 142 69
= 13742 13732
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
+ 142 70
= 13731 13750
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
+ 142 163
+ 755 330
= 13758 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
+ 755 163
+ 17 330
= 13767 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
= 13758 13768
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
imp 13775 13782
imp 13766 13783
+ 755 1590
= 13785 1602
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
= 13785 1593
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 1600 13799
imp 13792 13800
all 13801
spec 1588 1 2679
spec 1587 5 13803
spec 13802 17 13804
spec 13784 0 13805
+ 127 70
= 13742 13807
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
= 1545 13759
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13775 13821
spec 1612 1 2679
spec 1611 17 13823
spec 13822 5 13824
= 70 755
imp 13826 89
all 13827
imp 13828 89
+ 755 3626
+ 17 2882
= 13830 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13838 13775
imp 13829 13839
= 330 591
imp 13841 89
all 13842
imp 13843 89
+ 127 3691
+ 17 3271
= 13845 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 1600
imp 13844 13854
all 13855
spec 1622 1 2679
spec 1621 127 13857
spec 13856 17 13858
spec 13840 5 13859
mp 1632 2679 2679
intro 13861
intro 13862
mp 1634 2679 13863
intro 13864
dne 13865
mp 880 2679 2679
intro 13867
intro 13868
mp 1631 13866 13869
intro 13870
dne 13871
mp 880 13860 13872
mp 1567 13873 2679
mp 13814 13825 13874
mp 13757 13806 13875
spec 1625 1 2679
spec 1624 17 13877
mp 510 2679 2679
intro 13879
intro 13880
mp 1634 2679 13881
intro 13882
dne 13883
mp 510 13878 13884
mp 13749 13876 13885
mp 13739 13741 13886
mp 258 2679 13887
mp 880 2679 13872
imp 595 510
imp 759 13890
all 13891
imp 13892 89
imp 13829 13893
imp 13894 89
imp 13895 89
imp 7774 13896
mp 13895 2679 2679
intro 13898
intro 13899
mp 13897 2679 13900
intro 13901
dne 13902
mp 13892 2679 2679
intro 13904
intro 13905
mp 13894 13903 13906
intro 13907
dne 13908
spec 13891 1 13909
+ 755 69
= 13911 13732
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
spec 1554 127 13740
= 13911 13750
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
+ 591 163
= 13927 13759
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
= 13927 13768
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 13775 13941
imp 13934 13942
+ 901 1590
= 13944 1602
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
= 13944 1593
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 1600 13958
imp 13951 13959
all 13960
spec 1587 127 13803
spec 13961 17 13962
spec 13943 0 13963
+ 755 70
= 13742 13965
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
spec 13822 127 13824
= 70 591
imp 13974 89
all 13975
imp 13976 89
= 12736 13846
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13984 13775
imp 13977 13985
= 330 901
imp 13987 89
all 13988
imp 13989 89
+ 127 3647
+ 17 3299
= 13991 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 1600
imp 13990 14000
all 14001
spec 1621 142 13857
spec 14002 17 14003
spec 13986 127 14004
mp 759 14005 2679
+ 142 2882
= 13830 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
+ 591 3691
= 14015 13846
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
+ 17 3691
+ 591 3271
= 14023 14024
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14022 14031
+ 17 3647
= 14033 12757
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 13999 14040
all 14041
spec 1612 142 2679
spec 14042 127 14043
spec 14032 17 14044
mp 14014 14045 2679
mp 12733 14006 14046
mp 13972 13973 14047
mp 13926 13964 14048
mp 510 13878 2679
mp 13749 14049 14050
mp 13918 13919 14051
mp 880 13910 14052
mp 759 14053 2679
intro 14054
intro 14055
gen 14056
mp 1637 13889 14057
intro 14058
mp 1640 13888 14059
intro 14060
intro 14061
intro 14062
gen 14063
gen 14064
gen 14065
gen 14066
mp 1649 13730 14067
intro 14068
+ 0 1592
= 1591 14070
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
+ 17 12887
= 14078 1546
imp 14079 89
all 14080
imp 14081 89
spec 14075 0 2679
+ 5 8050
= 14084 13732
spec 14080 1 2679
= 14078 1
= 163 1
+ 0 163
= 1 14089
= 14089 1
+ 0 3724
spec 3 3724 2679
= 14089 2
refl 13732
law 14095
subst 14094 70 3724 8976 14096
subst 14091 14092 3724 14093 14097
subst 14090 13732 3724 14098 14096
subst 14088 3724 13732 14099 8976
subst 11821 70 5 2679 11823
subst 1702 70 13732 14100 14101
= 14078 25
refl 14084
law 14104
subst 14103 8050 0 12895 14105
subst 14087 5727 5 5733 14106
subst 14087 5 13732 14102 14107
mp 14085 14086 14108
intro 14109
mp 14082 14083 14110
intro 14111
mp 14077 2679 14112
intro 14113
gen 14114
mp 290 2679 14115
intro 14116
dne 14117
intro 14118
gen 14119
gen 14120
mp 1626 14069 14121
intro 14122
+ 127 2882
= 12725 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
+ 142 3271
= 12736 14132
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
+ 591 3647
+ 755 3299
= 14140 14141
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
* 901 739
+ 755 14149
= 14150 14132
imp 14151 89
all 14152
imp 14153 89
spec 14146 69 2679
* 591 69
+ 142 14156
* 591 70
+ 127 14158
= 14157 14159
spec 14152 70 2679
= 14150 1
* 11610 5
+ 142 14163
* 901 127
* 14165 17
+ 755 14166
= 14167 1
+ 755 11610
= 14169 1
= 12725 1
+ 127 12030
* 14165 5
+ 142 14173
= 14174 1
* 17 591
* 1 14176
+ 14177 127
* 901 163
+ 142 14179
= 1 14180
= 14180 1
+ 127 14177
spec 7574 14177 7575
= 14180 143
= 14179 1
* 591 3724
* 901 6425
= 14188 1
* 1 11610
* 5 14165
= 14191 59
spec 3615 17 3616
refl 14190
law 14194
subst 14192 11610 14176 14193 14195
* 3637 17
* 5 901
* 14198 1
* 5 3271
= 14199 14200
spec 85 591 12290
spec 14201 17 14202
* 2882 17
* 3691 127
= 14205 5676
spec 3615 1 3616
refl 14204
law 14208
subst 14206 2882 3637 14207 14209
= 1 14205
spec 3651 1 3652
spec 3694 17 14212
subst 14211 14204 14187 14213 14209
subst 14189 14204 14197 14210 14214
subst 14189 14197 14190 14203 14215
subst 14189 14190 14177 14196 14216
= 14179 3271
refl 14158
law 14219
subst 14218 70 3724 8976 14220
subst 14186 14187 14177 14217 14221
refl 14159
law 14223
subst 14185 14158 14177 14222 14224
subst 14182 14183 14178 14184 14225
subst 14181 14159 14178 14226 14224
= 14174 143
= 14173 1
* 14176 1
* 6226 5
= 14231 1
* 17 3637
* 127 14198
= 14234 1
* 3724 591
spec 12319 591 12320
* 70 591
* 163 901
= 14239 3614
refl 14238
law 14241
subst 14240 70 3724 8976 14242
= 1 14239
spec 12200 591 12330
subst 14244 14238 14233 14245 14242
subst 14235 14238 14236 14243 14246
subst 14235 14236 14177 14237 14247
* 17 2882
* 127 3691
= 14250 330
refl 14249
law 14252
subst 14251 2882 3637 14207 14253
* 6226 1
* 127 3271
= 14255 14256
spec 12328 591 12329
spec 14257 1 14258
subst 14232 14249 14233 14254 14259
subst 14232 14233 14177 14248 14260
= 14173 64
refl 12030
law 14263
subst 14262 11610 14176 14193 14264
subst 14229 14230 14177 14261 14265
refl 14172
law 14267
subst 14228 12030 14177 14266 14268
subst 14175 14183 14178 14184 14269
subst 14175 14178 14159 14227 14270
+ 142 64
= 12725 14272
= 1 14165
refl 11610
law 14275
subst 14274 11610 755 2679 14276
refl 1560
law 14278
subst 14273 755 11610 14277 14279
subst 14171 14172 14159 14271 14280
subst 14170 1560 14159 14281 2679
+ 755 3724
= 14167 14283
refl 14164
law 14285
subst 14284 11610 755 2679 14286
subst 14168 1558 14159 14282 14287
* 5 14176
+ 14289 142
= 1 14167
+ 142 14289
spec 7262 14289 7263
= 14167 7260
= 14166 1
* 14176 5
* 6226 17
= 14297 1
* 5 591
* 17 14299
* 17 901
* 127 14301
= 14302 1
* 3103 591
= 12312 12335
spec 12201 17 12202
spec 14305 591 14306
* 69 591
* 739 901
= 14309 3614
refl 14308
law 14311
subst 14310 69 3103 11586 14312
= 1 14309
= 1781 12267
spec 12328 5 12329
spec 14315 591 14316
subst 14314 14308 14300 14317 14312
subst 14303 14308 14304 14313 14318
subst 14303 14304 14289 14307 14319
* 17 3626
* 901 17
* 127 14322
= 14323 330
spec 3615 5 3616
refl 14321
law 14326
subst 14324 3626 14299 14325 14327
spec 14257 5 14258
subst 14298 14321 14300 14328 14329
subst 14298 14300 14289 14320 14330
= 14166 3724
refl 14163
law 14333
subst 14332 11610 14176 14193 14334
subst 14295 14296 14289 14331 14335
subst 14294 14163 14289 14336 14286
subst 14168 14292 14290 14293 14337
subst 14291 14164 14290 14338 14286
= 14150 7260
= 14149 1
* 591 3103
* 901 1823
= 14343 1
* 5 11610
* 17 14165
= 14346 70
refl 14345
law 14348
subst 14347 11610 14176 14193 14349
* 14299 17
* 14301 1
* 17 3271
= 14352 14353
spec 12201 591 12202
spec 14354 17 14355
* 3626 17
* 14322 127
= 14358 5676
refl 14357
law 14360
subst 14359 3626 14299 14325 14361
= 1 14358
* 14322 1
* 901 70
= 14364 14365
spec 3651 5 3652
spec 14366 17 14367
subst 14363 14357 14342 14368 14361
subst 14344 14357 14351 14362 14369
subst 14344 14351 14345 14356 14370
subst 14344 14345 14289 14350 14371
= 14149 3271
refl 14156
law 14374
subst 14373 69 3103 11586 14375
subst 14341 14342 14289 14372 14376
refl 14157
law 14378
subst 14340 14156 14289 14377 14379
subst 14162 14292 14290 14293 14380
subst 14162 14290 14164 14339 14381
subst 14162 14164 14159 14288 14382
mp 14160 14161 14383
intro 14384
mp 14154 14155 14385
intro 14386
mp 14148 2679 14387
intro 14388
gen 14389
mp 1563 2679 14390
intro 14391
dne 14392
mp 14139 2679 14393
intro 14394
gen 14395
mp 1566 2679 14396
intro 14397
dne 14398
mp 14131 2679 14399
intro 14400
gen 14401
mp 1616 2679 14402
intro 14403
dne 14404
intro 14405
intro 14406
gen 14407
gen 14408
gen 14409
gen 14410
mp 1623 14123 14411
intro 14412
spec 12731 1 2679
= 1593 1591
spec 12719 5 2679
+ 142 7826
= 1 14417
refl 1591
law 14419
subst 14418 1591 1593 2679 14420
mp 14415 14416 14421
intro 14422
mp 12721 14414 14423
intro 14424
mp 12733 2679 14425
intro 14426
gen 14427
mp 1596 2679 14428
intro 14429
dne 14430
mp 12724 2679 14431
intro 14432
gen 14433
mp 1599 2679 14434
intro 14435
dne 14436
intro 14437
gen 14438
gen 14439
gen 14440
mp 1613 14413 14441
intro 14442
= 13830 14124
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
= 14015 14132
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
+ 901 3647
= 14458 14141
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
* 1099 5
+ 1066 14466
+ 591 3394
= 14467 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
* 1066 148
+ 901 14476
= 14477 14141
imp 14478 89
all 14479
imp 14480 89
spec 14473 150 2679
* 901 150
+ 591 14483
* 901 25
+ 142 14485
= 14484 14486
spec 14479 25 2679
= 14477 1
+ 591 14165
+ 14490 3691
* 1066 142
+ 901 14492
* 1066 17
+ 14493 14494
= 14495 1
+ 755 14322
+ 14497 3691
+ 591 4057
+ 14499 14494
= 14500 1
+ 12736 14322
+ 591 14494
+ 14503 4057
= 14504 1
+ 14132 14322
+ 755 3647
+ 14507 4057
= 14508 1
+ 14301 142
+ 3614 14510
* 1066 150
+ 755 14512
= 1 14513
= 14513 1
+ 3614 14301
+ 142 14516
* 5 1066
* 127 1066
+ 14518 14519
+ 755 14520
= 14521 1
+ 142 14301
+ 3614 14523
+ 755 14519
+ 14518 14525
+ 14518 1
= 14526 14527
spec 7262 14301 7263
refl 14524
law 14530
subst 14528 14523 14510 14529 14531
+ 755 14527
+ 14518 7260
= 14533 14534
spec 7275 3614 7276
spec 14535 14301 14536
subst 14522 14524 14511 14532 14537
= 14513 7260
= 14512 1
* 901 42
* 1066 5674
= 14542 1
+ 3271 14322
+ 3647 4057
= 14545 1
+ 3614 14322
+ 14518 4057
= 14548 14527
* 1 1066
= 3299 14550
spec 66 901 2679
spec 14551 17 14552
refl 14547
law 14554
subst 14549 14322 14301 14553 14555
+ 1 4057
= 14545 14557
spec 14551 1 14552
refl 14544
law 14560
subst 14558 3271 3614 14559 14561
subst 14546 14547 14516 14556 14562
* 1066 8
+ 3647 3299
= 14564 14565
* 1099 8
+ 14466 3394
= 14567 14568
all 14569
spec 74 901 2679
spec 14570 1 14571
spec 14566 17 14572
subst 14543 14544 14516 14563 14573
= 14512 3299
spec 5695 1 5696
refl 14485
law 14577
subst 14575 25 42 14576 14578
subst 14540 14541 14516 14574 14579
refl 14486
law 14581
subst 14539 14485 14516 14580 14582
subst 14515 14517 14511 14538 14583
subst 14514 14486 14511 14584 14582
+ 3614 142
+ 14586 14301
+ 14518 755
+ 14588 14519
= 14589 1
+ 14588 1
= 14591 14534
* 17 1099
+ 14593 5
+ 14594 1
+ 14593 8
= 14595 14596
all 14597
spec 23 3614 2679
spec 14598 142 14599
spec 14592 14301 14600
subst 14590 14524 14511 14532 14601
+ 14586 14322
+ 14588 4057
= 14604 14591
refl 14603
law 14606
subst 14605 14322 14301 14553 14607
= 14508 14557
= 14507 1
+ 142 3614
spec 7262 3614 7263
= 14507 7260
refl 14132
law 14614
subst 14613 3271 3614 14559 14615
subst 14610 14611 14586 14612 14616
refl 14506
law 14618
subst 14609 14132 14586 14617 14619
subst 14509 14603 14587 14608 14620
subst 14509 14587 14511 14602 14621
subst 14509 14511 14486 14585 14622
= 14504 14557
refl 14502
law 14625
subst 14624 12736 14132 2679 14626
subst 14505 14506 14486 14623 14627
+ 14301 755
+ 14198 14629
= 1 14504
+ 14198 755
+ 14632 14301
* 17 1066
+ 14634 591
+ 14635 14519
= 14636 1
+ 755 14301
+ 14198 14638
+ 591 14519
+ 14634 14640
+ 14634 1
= 14641 14642
+ 1 591
= 7272 14644
spec 15 755 2679
spec 14645 14301 14646
refl 14639
law 14648
subst 14643 14638 14629 14647 14649
+ 14635 1
+ 14634 7272
= 14651 14652
* 127 1099
+ 14654 5
+ 14655 1
+ 14654 8
= 14656 14657
all 14658
spec 23 14198 2679
spec 14659 755 14660
spec 14653 14301 14661
subst 14637 14639 14630 14650 14662
+ 14632 14322
+ 14635 4057
= 14665 14651
refl 14664
law 14667
subst 14666 14322 14301 14553 14668
= 14503 1
+ 755 14198
spec 14645 14198 14646
= 14503 7272
spec 14551 5 14552
refl 12736
law 14675
subst 14673 3691 14198 14674 14676
subst 14670 14671 14632 14672 14677
subst 14624 12736 14632 14678 14626
subst 14505 14664 14633 14669 14679
subst 14505 14633 14630 14663 14680
subst 14631 14502 14630 14681 14626
+ 14629 14198
+ 14519 591
+ 14684 14634
= 14685 1
+ 14301 14632
+ 14519 14642
+ 14519 1
+ 14634 14689
= 14688 14690
* 142 1099
+ 14692 8
+ 14692 1
+ 5 14694
= 14693 14695
all 14696
spec 34 14301 2679
spec 14697 14198 14698
spec 14691 755 14699
+ 14301 14671
+ 591 14634
+ 14519 14702
= 14703 14689
refl 14701
law 14705
subst 14704 14671 14632 14672 14706
+ 14684 1
+ 14519 7272
= 14708 14709
+ 14692 5
+ 14711 1
= 14712 14693
all 14713
spec 23 14301 2679
spec 14714 755 14715
spec 14710 14198 14716
subst 14686 14701 14687 14707 14717
subst 14686 14687 14630 14700 14718
+ 14629 3691
+ 14684 14494
= 14721 14708
refl 14720
law 14723
subst 14722 3691 14198 14674 14724
+ 1 14494
= 14500 14726
= 14499 1
= 14499 7272
refl 14497
law 14730
subst 14729 14322 14301 14553 14731
subst 14728 14638 14629 14647 14732
refl 14498
law 14734
subst 14727 14497 14629 14733 14735
subst 14501 14720 14683 14725 14736
subst 14501 14683 14630 14719 14737
subst 14501 14630 14502 14682 14738
subst 14501 14502 14486 14628 14739
= 14495 14726
refl 14491
law 14742
subst 14741 14490 14497 2679 14743
subst 14496 14498 14486 14740 14744
+ 6226 591
+ 14198 14746
= 1 14495
+ 14746 14198
* 142 1066
+ 14750 901
+ 14751 14634
= 14752 1
+ 14198 591
+ 6226 14754
+ 14750 14642
+ 14750 1
+ 14634 14757
= 14756 14758
+ 6218 8
+ 6218 1
+ 5 14761
= 14760 14762
all 14763
spec 34 6226 2679
spec 14764 14198 14765
spec 14759 591 14766
+ 591 14198
+ 6226 14768
+ 901 14634
+ 14750 14770
= 14771 14757
+ 901 1
+ 1 901
= 14773 14774
spec 15 591 2679
spec 14775 14198 14776
refl 14769
law 14778
subst 14772 14768 14754 14777 14779
+ 14751 1
+ 14750 14773
= 14781 14782
+ 6218 5
+ 14784 1
= 14785 14760
all 14786
spec 23 6226 2679
spec 14787 591 14788
spec 14783 14198 14789
subst 14753 14769 14755 14780 14790
subst 14753 14755 14747 14767 14791
+ 14746 3691
+ 14751 14494
= 14794 14781
refl 14793
law 14796
subst 14795 3691 14198 14674 14797
= 14493 1
+ 591 6226
spec 14775 6226 14776
= 14493 14773
spec 14551 127 14552
refl 14490
law 14804
subst 14802 14165 6226 14803 14805
subst 14799 14800 14746 14801 14806
subst 14741 14490 14746 14807 14743
subst 14496 14793 14749 14798 14808
subst 14496 14749 14747 14792 14809
subst 14748 14491 14747 14810 14743
+ 14198 6226
+ 591 14812
+ 14634 14750
+ 901 14814
= 14815 1
+ 14198 14800
+ 901 14750
+ 14634 14818
= 14819 14642
refl 14817
law 14821
subst 14820 14800 14746 14801 14822
+ 901 14642
+ 14634 14773
= 14824 14825
+ 1066 8
+ 1066 1
+ 5 14828
= 14827 14829
all 14830
spec 34 591 2679
spec 14831 14198 14832
spec 14826 6226 14833
subst 14816 14817 14747 14823 14834
= 14477 14773
= 14476 1
* 901 5674
* 1066 7248
= 14839 1
+ 3691 14165
+ 14494 14492
= 14842 1
+ 14198 14165
+ 14634 14492
= 14845 14642
refl 14844
law 14847
subst 14846 14165 6226 14803 14848
+ 1 14492
= 14842 14850
refl 14841
law 14852
subst 14851 3691 14198 14674 14853
subst 14843 14844 14812 14849 14854
* 1066 25
+ 14494 3299
= 14856 14857
spec 14570 5 14571
spec 14858 127 14859
subst 14840 14841 14812 14855 14860
= 14476 3299
spec 7574 5 7575
refl 14483
law 14864
subst 14862 150 5674 14863 14865
subst 14837 14838 14812 14861 14866
refl 14484
law 14868
subst 14836 14483 14812 14867 14869
subst 14489 14813 14747 14835 14870
subst 14489 14747 14491 14811 14871
subst 14489 14491 14486 14745 14872
mp 14487 14488 14873
intro 14874
mp 14481 14482 14875
intro 14876
mp 14475 2679 14877
intro 14878
gen 14879
mp 14135 2679 14880
intro 14881
dne 14882
mp 14465 2679 14883
intro 14884
gen 14885
mp 14138 2679 14886
intro 14887
dne 14888
mp 14457 2679 14889
intro 14890
gen 14891
mp 1563 2679 14892
intro 14893
dne 14894
mp 14450 2679 14895
intro 14896
gen 14897
mp 1566 2679 14898
intro 14899
dne 14900
intro 14901
intro 14902
gen 14903
gen 14904
gen 14905
gen 14906
mp 1589 14443 14907
intro 14908
+ 127 161
= 1592 14910
imp 14911 89
all 14912
imp 14913 89
= 1592 161
imp 14915 89
all 14916
imp 14917 89
= 1559 7331
imp 14919 89
all 14920
imp 14921 89
imp 14922 5579
imp 2946 14923
= 2882 18
imp 14925 89
all 14926
imp 14927 89
imp 14928 3744
imp 9783 14929
all 14930
spec 1543 127 2679
spec 14931 17 14932
spec 14924 163 14933
= 163 163
spec 14916 5 2679
refl 163
law 14937
mp 14935 14936 14938
intro 14939
mp 14918 14934 14940
= 330 1545
spec 14912 1 2679
= 1590 1
= 1 14910
refl 1545
law 14946
subst 14945 1545 1546 2679 14947
+ 0 1590
= 1 14949
= 14949 1
+ 0 5676
spec 3 5676 2679
= 14949 2
refl 1546
law 14955
subst 14954 330 5676 12296 14956
subst 14951 14952 5676 14953 14957
subst 14950 1546 5676 14958 14956
subst 14944 5676 1546 14959 12296
subst 14944 1546 1545 14948 14960
mp 14942 14943 14961
intro 14962
mp 14914 14941 14963
mp 1617 2679 14964
intro 14965
gen 14966
mp 1549 2679 14967
intro 14968
dne 14969
mp 334 2679 14970
intro 14971
gen 14972
mp 1552 2679 14973
intro 14974
dne 14975
intro 14976
gen 14977
gen 14978
mp 1556 14909 14979
intro 14980
= 330 5915
imp 14982 89
all 14983
imp 14984 89
= 1592 18
imp 14986 89
all 14987
imp 14988 89
imp 14989 4007
imp 3731 14990
= 1559 18
imp 14992 89
all 14993
imp 14994 89
imp 14995 2946
imp 4518 14996
all 14997
spec 1538 17 2679
spec 14998 1 14999
spec 14991 5 15000
mp 338 15001 2679
subst 4007 8 13 8396 2679
mp 14985 15002 15003
intro 15004
intro 15005
gen 15006
gen 15007
gen 15008
mp 1544 14981 15009
intro 15010
+ 1966 1
= 15012 142
imp 15013 89
all 15014
imp 15015 89
spec 102 142 2679
subst 9783 0 17 8119 15017
intro 15018
= 128 0
imp 15020 89
all 15021
imp 15022 89
spec 1445 17 2679
+ 5847 1
+ 0 142
= 15025 15026
imp 15027 89
all 15028
imp 15029 89
+ 0 5
= 7332 15031
imp 15032 89
all 15033
imp 15034 89
= 143 0
imp 15036 89
all 15037
imp 15038 89
imp 15035 15039
+ 858 1
= 15041 18
imp 15042 89
all 15043
imp 15044 89
= 7260 17
imp 15046 89
all 15047
imp 15048 89
imp 15045 15049
all 15050
spec 181 17 2679
spec 15051 0 15052
spec 15040 127 15053
= 15012 15026
imp 15055 89
all 15056
imp 15057 89
= 15025 1966
imp 15059 89
all 15060
imp 15061 89
+ 5877 1
= 15063 9917
imp 15064 89
all 15065
imp 15066 89
+ 9917 1
= 15068 5
imp 15069 89
all 15070
imp 15071 89
= 15063 5
imp 15073 89
all 15074
imp 15075 89
imp 15072 15076
imp 15067 15077
+ 0 127
+ 755 591
+ 15080 1
= 15081 17
imp 15082 89
all 15083
imp 15084 89
= 15081 5
imp 15086 89
all 15087
imp 15088 89
imp 123 15089
imp 15085 15090
all 15091
+ 17 127
spec 140 15093 2679
spec 15092 2365 15094
spec 15078 15079 15095
= 15093 2365
= 5847 1
imp 15098 15076
spec 125 15093 2679
spec 15099 2365 15100
= 1 1966
spec 7574 17 7575
refl 2365
law 15104
subst 15102 2365 15093 15103 15105
mp 15097 15101 15106
mp 15062 15096 15107
= 143 15026
imp 15109 89
all 15110
imp 15111 89
= 15068 755
imp 15113 89
all 15114
imp 15115 89
= 7260 5
imp 15117 89
all 15118
imp 15119 89
imp 15120 15072
imp 15116 15121
+ 10686 1
= 15123 17
imp 15124 89
all 15125
imp 15126 89
= 15123 5
imp 15128 89
all 15129
imp 15130 89
imp 123 15131
imp 15127 15132
all 15133
spec 140 2365 2679
spec 15134 127 15135
spec 15122 15079 15136
mp 15016 15137 2679
= 127 15079
= 142 1
imp 15140 15120
spec 125 127 2679
spec 15141 15079 15142
= 1 15026
spec 3 127 2679
refl 15079
law 15146
subst 15144 15079 127 15145 15147
mp 15139 15143 15148
mp 15112 15138 15149
mp 15058 15108 15150
mp 15030 15054 15151
mp 15023 15024 15152
mp 1471 15019 15153
intro 15154
= 13153 142
imp 15156 89
all 15157
imp 15158 89
= 15012 1557
imp 15160 89
all 15161
imp 15162 89
= 15068 11610
imp 15164 89
all 15165
imp 15166 89
+ 11610 1
= 15168 5
imp 15169 89
all 15170
imp 15171 89
imp 15172 15072
imp 15167 15173
spec 15134 1592 15135
spec 15174 127 15175
= 2365 1592
= 1966 1
imp 15178 15072
spec 125 2365 2679
spec 15179 1592 15180
= 1 1557
refl 1592
law 15183
subst 15182 1592 2365 2679 15184
mp 15177 15181 15185
mp 15163 15176 15186
= 12943 142
imp 15188 89
all 15189
imp 15190 89
= 13153 7826
imp 15192 89
all 15193
imp 15194 89
* 591 127
= 15168 15196
imp 15197 89
all 15198
imp 15199 89
+ 15196 1
= 15201 5
imp 15202 89
all 15203
imp 15204 89
imp 15205 15172
imp 15200 15206
+ 14165 1
= 15208 17
imp 15209 89
all 15210
imp 15211 89
= 15208 5
imp 15213 89
all 15214
imp 15215 89
imp 123 15216
imp 15212 15217
all 15218
spec 140 1592 2679
spec 15219 1590 15220
spec 15207 127 15221
= 7260 755
imp 15223 89
all 15224
imp 15225 89
= 7272 591
imp 15227 89
all 15228
imp 15229 89
= 15168 3626
imp 15231 89
all 15232
imp 15233 89
imp 123 15234
imp 15230 15235
= 14773 901
imp 15237 89
all 15238
imp 15239 89
+ 14322 1
= 15241 3691
imp 15242 89
all 15243
imp 15244 89
imp 123 15245
imp 15240 15246
all 15247
= 14828 127
imp 15249 89
all 15250
imp 15251 89
+ 14494 1
= 15253 163
imp 15254 89
all 15255
imp 15256 89
imp 123 15257
imp 15252 15258
all 15259
all 15260
spec 172 142 2679
spec 15261 142 15262
spec 15248 1 15263
spec 15236 5 15264
spec 107 142 2679
mp 15226 15265 15266
imp 680 676
spec 221 5 2679
spec 15268 1 15269
mp 215 15270 2679
mp 219 15267 15271
mp 15195 15222 15272
= 1590 127
= 7826 1
imp 15275 15205
spec 125 1590 2679
spec 15276 127 15277
mp 15274 15278 2679
mp 15191 15273 15279
mp 15159 15187 15280
mp 15016 15155 15281
mp 3735 2679 15282
intro 15283
= 2882 142
imp 15285 89
all 15286
imp 15287 89
spec 15286 1 2679
= 12717 1966
+ 1 3626
= 15291 7573
= 3626 142
imp 15292 15293
+ 1 14322
= 15295 13
= 14322 5
imp 15296 15297
all 15298
spec 46 1559 2679
spec 15299 127 15300
spec 15294 142 15301
= 13830 1
+ 15196 3626
= 15304 1
* 591 150
= 15306 1
= 15306 2882
refl 7839
law 15309
subst 15308 25 5 2679 15310
subst 15307 1557 1966 2679 15311
= 1 15306
* 591 128
+ 15196 2882
= 15314 15315
* 901 8
+ 3691 3271
= 15317 15318
all 15319
spec 74 755 2679
spec 15320 17 15321
spec 15316 1 15322
subst 15313 7839 7840 15323 15310
subst 15305 7839 1966 15312 15324
= 13830 15291
= 1 15196
refl 7826
law 15328
subst 15327 7826 142 2679 15329
refl 12717
law 15331
subst 15326 142 7826 15330 15332
subst 15303 7840 1966 15325 15333
mp 15290 15302 15334
mp 3732 15289 15335
intro 15336
mp 15288 2679 15337
intro 15338
gen 15339
mp 122 2679 15340
intro 15341
dne 15342
mp 3735 2679 15343
intro 15344
mp 215 15284 15345
intro 15346
dne 15347
mp 3735 2679 15348
intro 15349
gen 15350
mp 7814 2679 15351
intro 15352
dne 15353
mp 3731 2679 15354
intro 15355
gen 15356
mp 333 2679 15357
intro 15358
dne 15359
intro 15360
intro 15361
gen 15362
gen 15363
gen 15364
mp 1539 15011 15365
intro 15366
mp 1514 2679 2679
intro 15368
intro 15369
mp 1516 2679 15370
intro 15371
dne 15372
mp 1513 15373 4704
intro 15374
dne 15375
mp 258 2679 15376
mp 1516 2679 13881
intro 15378
dne 15379
mp 510 2679 15380
imp 880 510
imp 759 15382
all 15383
imp 15384 89
imp 11630 15385
imp 15386 89
imp 15387 89
imp 7774 15388
mp 15387 2679 2679
intro 15390
intro 15391
mp 15389 2679 15392
intro 15393
dne 15394
mp 15384 2679 2679
intro 15396
intro 15397
mp 15386 15395 15398
intro 15399
dne 15400
spec 15383 1 15401
mp 880 15402 2679
mp 510 15403 2679
intro 15404
intro 15405
gen 15406
mp 1520 15381 15407
intro 15408
mp 1523 15377 15409
intro 15410
intro 15411
gen 15412
gen 15413
gen 15414
mp 1530 15367 15415
intro 15416
imp 1485 89
all 15418
imp 15419 89
imp 12939 89
all 15421
imp 15422 89
spec 15421 1 2679
imp 1659 12939
imp 1700 12966
all 15426
imp 13059 12992
all 15428
all 15429
spec 1489 127 2679
spec 15430 17 15431
spec 15427 5 15432
spec 15425 1 15433
mp 1461 15434 2679
mp 1485 15424 15435
intro 15436
mp 15423 2679 15437
intro 15438
gen 15439
mp 1463 2679 15440
intro 15441
dne 15442
mp 15420 2679 15443
intro 15444
gen 15445
mp 1466 13620 15446
intro 15447
dne 15448
mp 1506 2679 15449
intro 15450
= 5 5
imp 206 15452
+ 59 17
= 15454 17
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
imp 201 15459
imp 15460 89
imp 302 15461
imp 15462 89
imp 15453 15463
imp 15464 89
spec 1504 5 2679
intro 5395
mp 15453 2679 15467
mp 15462 15468 13683
intro 15469
mp 15465 15466 15470
intro 15471
mp 1506 2679 15472
intro 15473
mp 207 15451 15474
intro 15475
dne 15476
gen 15477
gen 15478
mp 1508 15417 15479
intro 15480
mp 1473 2679 13716
mp 806 2679 13710
spec 1476 5 2679
mp 1460 2679 13074
intro 15485
dne 15486
mp 1458 15484 15487
intro 15488
mp 1478 15483 15489
intro 15490
intro 15491
mp 1482 15482 15492
intro 15493
intro 15494
gen 15495
gen 15496
gen 15497
gen 15498
mp 1490 15481 15499
intro 15500
spec 729 1 2679
mp 302 15502 2679
imp 12848 89
all 15504
imp 15505 89
imp 12861 89
all 15507
imp 15508 89
subst 515 5 208 2679 5395
+ 13420 5
= 15511 142
imp 15512 89
all 15513
imp 15514 89
imp 15515 89
imp 2677 15516
imp 15517 89
imp 15518 89
all 15519
spec 707 1 2679
spec 706 17 15521
+ 3573 1
= 15523 755
imp 15524 89
imp 12490 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
= 7 940
imp 15534 89
all 15535
imp 15536 89
+ 945 1
= 15538 591
imp 15539 89
imp 15537 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
spec 15546 1 2679
imp 963 15513
imp 15550 89
spec 15528 5 2679
mp 963 2679 2679
mp 15512 15553 2679
intro 15554
mp 15551 15552 15555
intro 15556
mp 15530 15549 15557
intro 15558
mp 15548 2679 15559
intro 15560
gen 15561
mp 15514 2679 15562
intro 15563
dne 15564
intro 15565
mp 15515 2679 2679
intro 15567
intro 15568
mp 15517 2679 15569
intro 15570
dne 15571
mp 15515 15566 15572
intro 15573
mp 2677 2679 2679
intro 15575
intro 15576
mp 15517 2679 15577
intro 15578
dne 15579
mp 2677 15574 15580
intro 15581
mp 15518 15582 2679
mp 15533 2679 15583
intro 15584
gen 15585
mp 15520 15522 15586
intro 15587
dne 15588
subst 15509 208 5 15510 15589
mp 15506 2679 15590
intro 15591
gen 15592
mp 211 15503 15593
intro 15594
dne 15595
intro 15596
gen 15597
gen 15598
mp 1470 15501 15599
intro 15600
mp 102 2679 12138
spec 92 1 2679
mp 92 2679 15603
intro 2679
intro 15605
gen 15606
mp 1449 15604 15607
intro 15608
mp 1452 15602 15609
intro 15610
gen 15611
mp 1456 15601 15612
intro 15613
spec 229 1 2679
spec 228 0 15615
mp 1444 15616 2679
mp 112 15617 2714
intro 15618
gen 15619
mp 1446 15614 15620
intro 15621
intro 11855
intro 15623
gen 15624
intro 15625
gen 15626
gen 15627
mp 1441 15622 15628
intro 15629
imp 2946 291
imp 13829 15631
spec 342 1 2679
spec 341 127 15633
spec 15632 17 15634
mp 880 15635 2679
mp 1617 15636 2679
mp 510 7792 15637
mp 258 15638 2679
intro 15639
intro 15640
gen 15641
intro 15642
intro 15643
gen 15644
gen 15645
gen 15646
mp 1436 15630 15647
intro 15648
= 9758 1389
imp 15650 89
all 15651
imp 15652 89
+ 1394 434
= 17 15654
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 15653 15659
imp 15660 89
imp 15661 89
imp 1386 15662
imp 15663 89
imp 15664 89
imp 571 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 2217 2203
imp 15674 89
imp 15675 89
imp 571 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 2314 119
imp 15684 15685
= 435 5303
imp 15687 89
all 15688
imp 15689 89
+ 5308 142
= 17 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15690 15696
imp 15697 89
imp 15698 89
imp 5300 15699
imp 15700 89
imp 15701 89
imp 571 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 5328 119
imp 15710 15711
all 15712
imp 9633 119
imp 5354 15714
all 15715
all 15716
spec 1377 127 2679
spec 15717 183 15718
spec 15713 1 15719
spec 15686 6 15720
mp 1414 15721 2679
imp 2217 5503
imp 15723 89
imp 15724 89
imp 571 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 5271 15733
imp 5620 15734
imp 1169 3800
all 15736
all 15737
imp 15738 1218
imp 15739 89
imp 15740 89
imp 571 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 1245 15749
imp 6654 15750
all 15751
spec 1233 127 2679
spec 15752 17 15753
spec 15735 5 15754
mp 1372 15755 2679
mp 1332 15756 2679
mp 15673 15722 15757
intro 15758
mp 1416 2679 15759
spec 15686 5 15720
mp 1414 15761 2679
imp 5273 2314
imp 5620 15763
imp 15738 1189
imp 15765 89
imp 15766 89
imp 571 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 1247 15775
imp 6654 15776
all 15777
spec 1204 127 2679
spec 15778 17 15779
spec 15764 5 15780
mp 1372 15781 2679
mp 1334 15782 2679
mp 5257 15762 15783
intro 15784
mp 1417 15760 15785
intro 15786
intro 15787
intro 15788
gen 15789
gen 15790
gen 15791
gen 15792
mp 1426 15649 15793
intro 15794
imp 1414 119
imp 5257 15796
all 15797
all 15798
imp 1376 15799
all 15800
imp 5094 4964
imp 15802 89
imp 15803 89
imp 571 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 5116 119
imp 15812 15813
all 15814
all 15815
ind 1376
imp 5143 206
spec 1281 17 2679
spec 15818 1 15819
mp 5116 15820 2679
subst 261 1 0 15821 4728
spec 15818 5 15819
mp 15812 15823 2679
subst 1702 0 1 15822 15824
intro 15825
intro 15826
gen 15827
gen 15828
mp 15816 15817 15829
imp 5271 10008
imp 5273 1702
imp 15832 89
imp 15831 15833
imp 15834 89
imp 15835 89
imp 5620 15836
imp 15837 89
imp 15838 89
all 15839
imp 5331 209
imp 5333 119
imp 15842 89
imp 15841 15843
imp 15844 89
imp 15845 89
imp 10670 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 2314 15851
imp 5370 209
imp 5372 119
imp 15854 89
imp 15853 15855
imp 15856 89
imp 15857 89
imp 9633 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15775 15863
all 15864
spec 1347 127 2679
spec 15865 17 15866
spec 15852 5 15867
mp 5257 15868 2679
imp 11085 89
imp 15870 89
imp 10670 15871
imp 15872 89
imp 15873 89
all 15874
imp 10289 209
imp 10290 119
imp 15877 89
imp 15876 15878
imp 15879 89
imp 15880 89
imp 10287 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 5328 15886
imp 7165 1318
imp 15888 89
imp 15889 89
imp 571 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 7192 209
imp 7194 119
imp 15900 89
imp 15899 15901
imp 15902 89
imp 15903 89
imp 15898 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 7484 15909
all 15910
spec 1347 142 2679
spec 15911 127 15912
spec 15887 5 15913
mp 15684 15914 2679
= 127 17
mp 11085 2679 11212
intro 15917
dne 15918
mp 5333 15919 2679
subst 1472 17 1 15920 8118
= 2970 3806
imp 15922 89
all 15923
imp 15924 89
+ 3811 755
= 17 15926
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
imp 15925 15931
imp 15932 89
imp 15933 89
imp 10263 15934
imp 15935 89
imp 15936 89
imp 571 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 10287 1702
imp 15945 15946
imp 11474 119
imp 11125 15948
all 15949
spec 15950 5 2679
spec 15947 1 15951
mp 5293 15952 2679
mp 10670 15953 2679
subst 1702 1 17 15921 15954
imp 5331 10797
imp 5333 1701
imp 15957 89
imp 15956 15958
mp 15957 2679 2679
intro 15960
intro 15961
mp 15959 2679 15962
intro 15963
dne 15964
mp 5333 15965 2679
subst 15140 5 17 15955 15966
mp 15916 2679 15967
intro 15968
mp 11085 2679 11307
intro 15970
dne 15971
mp 5331 15972 2679
subst 1472 17 208 15973 8118
= 183 208
subst 15975 5 1 15954 5682
subst 5719 208 17 15974 15976
mp 15956 2679 2679
intro 15978
intro 15979
mp 15959 2679 15980
intro 15981
dne 15982
mp 5331 15983 2679
subst 15140 6 17 15977 15984
mp 15916 2679 15985
intro 15986
mp 5333 15969 15987
intro 15988
dne 15989
intro 15990
mp 15870 2679 2679
intro 15992
intro 15993
mp 15872 2679 15994
intro 15995
dne 15996
mp 15870 15991 15997
intro 15998
mp 10670 2679 2679
intro 16000
intro 16001
mp 15872 2679 16002
intro 16003
dne 16004
mp 10670 15999 16005
intro 16006
mp 15873 16007 2679
mp 15916 2679 16008
intro 16009
gen 16010
mp 15875 15915 16011
intro 16012
dne 16013
intro 16014
mp 15835 2679 2679
intro 16016
intro 16017
mp 15837 2679 16018
intro 16019
dne 16020
mp 15835 16015 16021
intro 16022
mp 5620 2679 2679
intro 16024
intro 16025
mp 15837 2679 16026
intro 16027
dne 16028
mp 5620 16023 16029
intro 16030
mp 15838 16031 2679
mp 37 2679 16032
intro 16033
gen 16034
mp 15840 15869 16035
intro 16036
dne 16037
intro 16038
intro 16039
gen 16040
gen 16041
intro 16042
gen 16043
mp 15801 15830 16044
gen 16045
mp 1378 15795 16046
intro 16047
imp 15840 89
imp 5331 8101
imp 5333 13136
imp 16051 89
imp 16050 16052
imp 16053 89
imp 16054 89
imp 10670 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
* 940 17
s 16061
= 7 16062
imp 16063 89
all 16064
imp 16065 89
* 1 16062
+ 16067 5
= 127 16068
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
imp 16066 16073
imp 16074 89
imp 16075 89
all 16076
= 755 583
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 581 16082
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
all 16087
spec 727 5 2679
spec 16088 1 16089
spec 725 127 16090
imp 10289 12156
imp 10290 15140
imp 16093 89
imp 16092 16094
imp 16095 89
imp 16096 89
imp 10287 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
spec 16100 1 2679
= 142 564
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
imp 562 16108
imp 16109 89
= 591 583
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 581 16115
imp 16116 89
= 591 609
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
imp 607 16122
imp 16123 89
imp 2126 16124
= 591 623
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 622 16130
imp 16131 89
imp 2128 16132
imp 16133 89
imp 16125 16134
imp 16135 89
imp 16117 16136
imp 2075 16137
all 16138
all 16139
= 184 2095
imp 16141 89
all 16142
imp 16143 89
+ 2100 17
= 142 16145
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 16144 16150
imp 16151 89
imp 16152 89
imp 16140 16153
imp 16154 89
imp 16155 89
imp 16110 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
spec 10668 17 2679
s 4876
= 298 16163
imp 16164 89
all 16165
imp 16166 89
* 1 16163
+ 16168 0
= 127 16169
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 16167 16174
imp 16175 89
* 601 142
s 16177
= 600 16178
imp 16179 89
all 16180
imp 16181 89
* 1 16178
+ 16183 6
= 755 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16182 16189
imp 16190 89
imp 1292 16191
= 7 16178
imp 16193 89
all 16194
imp 16195 89
+ 16183 5
= 755 16197
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 16196 16202
imp 16203 89
imp 1294 16204
imp 16205 89
imp 16192 16206
imp 16207 89
imp 1123 16208
imp 1286 16209
all 16210
all 16211
imp 16212 16076
imp 16213 89
imp 16214 89
imp 16176 16215
imp 16216 89
spec 16159 5 2679
mp 16176 2679 2679
= 480 2179
imp 16220 89
all 16221
imp 16222 89
= 7 771
imp 16224 89
all 16225
imp 16226 89
* 1 771
+ 16228 5
= 591 16229
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
imp 16227 16234
imp 16235 89
* 399 755
s 16237
= 600 16238
imp 16239 89
all 16240
imp 16241 89
* 1 16238
+ 16243 6
= 591 16244
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 16242 16249
imp 16250 89
imp 11193 16251
= 7 16238
imp 16253 89
all 16254
imp 16255 89
+ 16243 5
= 591 16257
imp 16258 89
all 16259
imp 16260 89
imp 16261 89
imp 16256 16262
imp 16263 89
imp 11195 16264
imp 16265 89
imp 16252 16266
imp 16267 89
imp 16236 16268
imp 16223 16269
* 601 591
s 16271
= 600 16272
imp 16273 89
all 16274
imp 16275 89
* 1 16272
+ 16277 6
= 901 16278
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 16276 16283
imp 16284 89
imp 3793 16285
= 7 16272
imp 16287 89
all 16288
imp 16289 89
+ 16277 5
= 901 16291
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
imp 16290 16296
imp 16297 89
imp 3795 16298
imp 16299 89
imp 16286 16300
imp 16301 89
imp 910 16302
imp 5297 16303
all 16304
spec 16305 5 2679
spec 16270 1 16306
= 14773 1379
imp 16308 89
all 16309
imp 16310 89
= 14828 5
imp 16312 89
all 16313
imp 16314 89
imp 16315 2706
imp 13187 16316
= 435 17
imp 16318 89
all 16319
imp 16320 89
imp 123 13349
imp 16321 16322
all 16323
spec 140 6 2679
spec 16324 591 16325
spec 16317 1165 16326
mp 1286 16327 2679
spec 117 591 2679
mp 16311 16328 16329
mp 1383 16307 16330
mp 1123 16331 2679
intro 16332
intro 16333
gen 16334
gen 16335
mp 16212 2679 16336
mp 16075 16337 2679
intro 16338
mp 16214 16219 16339
intro 16340
mp 16217 16218 16341
intro 16342
mp 16161 16162 16343
intro 16344
mp 10670 2679 16345
* 1387 17
s 16347
= 600 16348
imp 16349 89
all 16350
imp 16351 89
* 1 16348
+ 16353 6
= 127 16354
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
imp 16352 16359
imp 16360 89
= 435 16348
imp 16362 89
all 16363
imp 16364 89
+ 16353 142
= 127 16366
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 16365 16371
imp 16372 89
* 2187 127
s 16374
= 2970 16375
imp 16376 89
all 16377
imp 16378 89
* 1 16375
+ 16380 755
= 142 16381
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 16379 16386
imp 16387 89
= 7 16375
imp 16389 89
all 16390
imp 16391 89
+ 16380 5
= 142 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16392 16398
imp 16399 89
imp 16400 15140
imp 16388 16401
* 5301 142
s 16403
= 184 16404
imp 16405 89
all 16406
imp 16407 89
* 1 16404
+ 16409 17
= 755 16410
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 16408 16415
imp 16416 89
= 7 16404
imp 16418 89
all 16419
imp 16420 89
+ 16409 5
= 755 16422
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
imp 16421 16427
imp 16428 89
imp 16429 119
imp 16417 16430
all 16431
= 184 771
imp 16433 89
all 16434
imp 16435 89
+ 16228 17
= 591 16437
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 16436 16442
imp 16443 89
imp 16236 119
imp 16444 16445
all 16446
all 16447
= 901 845
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 843 16453
imp 16454 89
= 901 994
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 993 16460
imp 16461 89
imp 16462 119
imp 16455 16463
all 16464
all 16465
all 16466
spec 1007 17 2679
spec 16467 5 16468
spec 16448 434 16469
spec 16432 127 16470
spec 16402 208 16471
mp 16373 16472 2679
imp 5331 16361
= 7 16348
imp 16475 89
all 16476
imp 16477 89
+ 16353 5
= 127 16479
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
imp 16478 16484
imp 16485 89
imp 5333 16486
imp 16487 89
imp 16474 16488
= 2970 940
imp 16490 89
all 16491
imp 16492 89
= 3572 1165
imp 16494 89
all 16495
imp 16496 89
* 1165 127
s 16498
= 7 16499
imp 16500 89
all 16501
imp 16502 89
* 1 16499
+ 16504 5
= 142 16505
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 16503 16510
imp 16511 89
= 600 16375
imp 16513 89
all 16514
imp 16515 89
+ 16380 6
= 142 16517
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 16516 16522
imp 16523 89
imp 10289 16524
imp 10290 16400
imp 16526 89
imp 16525 16527
imp 16528 89
imp 16512 16529
imp 16497 16530
imp 1383 16209
all 16532
spec 16533 142 2679
spec 16531 1 16534
spec 107 434 2679
mp 16493 16535 16536
mp 16075 16537 2679
mp 16474 2679 2679
intro 16539
intro 16540
mp 16489 16538 16541
intro 16542
dne 16543
mp 5331 16544 2679
mp 16361 16473 16545
intro 16546
mp 16050 2679 16547
spec 16402 1 16471
mp 16373 16549 2679
mp 16487 2679 2679
intro 16551
intro 16552
mp 16489 16538 16553
intro 16554
dne 16555
mp 5333 16556 2679
mp 16486 16550 16557
intro 16558
mp 16051 16548 16559
intro 16560
mp 16054 16346 16561
intro 16562
mp 16057 16103 16563
intro 16564
mp 16102 2679 16565
intro 16566
gen 16567
mp 16077 16091 16568
intro 16569
dne 16570
intro 16571
mp 1188 2679 2679
intro 16573
intro 16574
mp 1190 2679 16575
intro 16576
dne 16577
mp 1188 16572 16578
intro 16579
mp 1172 2679 2679
intro 16581
intro 16582
mp 1190 2679 16583
intro 16584
dne 16585
mp 1172 16580 16586
intro 16587
mp 1191 2679 2679
intro 16589
intro 16590
mp 1193 2679 16591
intro 16592
dne 16593
mp 1191 16588 16594
intro 16595
mp 571 2679 2679
intro 16597
intro 16598
mp 1193 2679 16599
intro 16600
dne 16601
mp 571 16596 16602
intro 16603
mp 1194 16604 2679
mp 16060 2679 16605
intro 16606
gen 16607
mp 1196 2679 16608
intro 16609
dne 16610
mp 16049 2679 16611
intro 16612
gen 16613
mp 1199 2679 16614
intro 16615
dne 16616
intro 16617
gen 16618
gen 16619
gen 16620
mp 1348 16048 16621
intro 16622
= 435 16163
imp 16624 89
all 16625
imp 16626 89
+ 16168 142
= 127 16628
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 16627 16633
imp 16634 89
= 7 16163
imp 16636 89
all 16637
imp 16638 89
+ 16168 5
= 127 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 16639 16645
imp 16646 89
imp 16647 13136
imp 16635 16648
s 5699
= 184 16650
imp 16651 89
all 16652
imp 16653 89
* 1 16650
+ 16655 17
= 142 16656
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
imp 16654 16661
imp 16662 89
= 7 16650
imp 16664 89
all 16665
imp 16666 89
+ 16655 5
= 142 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 16667 16673
imp 16674 89
imp 16675 119
imp 16663 16676
all 16677
= 591 845
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 843 16683
imp 16684 89
= 591 994
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 993 16690
imp 16691 89
imp 16692 119
imp 16685 16693
all 16694
all 16695
all 16696
spec 1007 5 2679
spec 16697 1 16698
spec 1005 0 16699
spec 16678 17 16700
spec 16649 0 16701
mp 1267 16702 2679
mp 571 16703 2679
intro 16704
mp 1267 2679 2679
intro 16706
intro 16707
mp 1269 2679 16708
intro 16709
dne 16710
mp 1267 16705 16711
intro 16712
mp 1255 2679 2679
intro 16714
intro 16715
mp 1269 2679 16716
intro 16717
dne 16718
mp 1255 16713 16719
intro 16720
mp 1270 2679 2679
intro 16722
intro 16723
mp 1272 2679 16724
intro 16725
dne 16726
mp 1270 16721 16727
intro 16728
mp 1272 2679 16599
intro 16730
dne 16731
mp 571 16729 16732
intro 16733
mp 1273 16734 2679
mp 1471 2679 16735
intro 16736
gen 16737
mp 1275 2679 16738
intro 16739
dne 16740
mp 292 2679 16741
intro 16742
gen 16743
mp 1278 2679 16744
intro 16745
dne 16746
intro 16747
gen 16748
gen 16749
mp 1282 16623 16750
intro 16751
imp 1200 89
all 16753
imp 16754 89
imp 1237 16755
all 16756
imp 1279 89
all 16758
imp 16759 89
ind 1237
spec 16758 0 2679
spec 650 1 2679
mp 650 16762 16763
intro 16764
mp 16760 16761 16765
imp 1414 89
all 16767
imp 16768 89
spec 16767 1 2679
imp 1334 1414
imp 1329 16771
imp 1169 2133
all 16773
all 16774
imp 16775 1189
imp 16776 89
imp 16777 89
imp 571 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 618 16786
imp 5189 16787
all 16788
spec 1204 17 2679
spec 16789 5 16790
spec 16772 1 16791
mp 1161 16792 2679
mp 1164 16793 2679
mp 1200 16770 16794
intro 16795
mp 16769 2679 16796
intro 16797
spec 16767 208 2679
= 400 1389
imp 16800 89
all 16801
imp 16802 89
+ 1394 394
= 17 16804
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
imp 16803 16809
imp 16810 89
imp 16811 89
imp 1386 16812
imp 16813 89
imp 16814 89
imp 571 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 1332 16823
imp 1329 16824
imp 16775 1218
imp 16826 89
imp 16827 89
imp 571 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 598 16836
imp 5189 16837
all 16838
spec 1233 17 2679
spec 16839 5 16840
spec 16825 1 16841
mp 1161 16842 2679
mp 1163 16843 2679
mp 1229 16799 16844
intro 16845
mp 16769 2679 16846
intro 16847
mp 1164 16798 16848
intro 16849
dne 16850
mp 16769 2679 16851
intro 16852
gen 16853
mp 1236 2679 16854
intro 16855
dne 16856
intro 16857
gen 16858
mp 16757 16766 16859
gen 16860
mp 1239 16752 16861
intro 16862
+ 1387 1
= 16864 2189
imp 16865 89
all 16866
imp 16867 89
+ 2194 940
= 17 16869
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
imp 16868 16874
imp 16875 89
imp 16876 89
imp 2217 16877
imp 16878 89
imp 16879 89
imp 571 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
= 7 768
imp 16889 89
all 16890
imp 16891 89
* 1 768
+ 16893 5
= 591 16894
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 16892 16899
imp 16900 89
imp 16901 590
imp 2183 16902
all 16903
all 16904
imp 16905 89
imp 16876 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
all 16912
imp 910 590
imp 5297 16914
all 16915
all 16916
imp 16917 89
imp 5316 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
= 1099 1068
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
imp 1065 16931
imp 16932 89
imp 16933 590
imp 1059 16934
all 16935
all 16936
imp 16937 89
imp 1055 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
all 16946
all 16947
spec 1091 5 2679
spec 16948 1 16949
spec 1089 394 16950
spec 16926 183 16951
+ 2187 1
= 16953 5303
imp 16954 89
all 16955
imp 16956 89
+ 5308 1165
= 17 16958
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
imp 16957 16963
imp 16964 89
imp 16965 89
imp 5300 16966
imp 16967 89
imp 16968 89
imp 571 16969
imp 16970 89
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
all 16975
imp 16976 89
+ 5301 1
= 16978 9978
imp 16979 89
all 16980
imp 16981 89
+ 9983 1379
= 17 16983
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
imp 16982 16988
imp 16989 89
imp 16990 89
imp 9975 16991
imp 16992 89
imp 16993 89
imp 571 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 10289 16876
= 2970 2189
imp 17004 89
all 17005
imp 17006 89
+ 2194 755
= 17 17008
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 17007 17013
imp 17014 89
imp 10290 17015
imp 17016 89
imp 17003 17017
imp 17018 89
= 127 564
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
imp 562 17024
imp 17025 89
= 755 609
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
imp 607 17031
imp 17032 89
imp 3793 17033
= 755 623
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
imp 622 17039
imp 17040 89
imp 3795 17041
imp 17042 89
imp 17034 17043
imp 17044 89
imp 16084 17045
imp 5297 17046
all 17047
all 17048
= 127 16958
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
imp 16957 17054
imp 17055 89
imp 17056 89
imp 17049 17057
imp 17058 89
imp 17059 89
imp 17026 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
spec 17000 5 2679
spec 17063 1 2679
= 298 16650
imp 17068 89
all 17069
imp 17070 89
+ 16655 0
= 142 17072
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
imp 17071 17077
imp 17078 89
= 298 1165
imp 17080 89
all 17081
imp 17082 89
= 298 1379
imp 17084 89
all 17085
imp 17086 89
* 51 142
s 17088
= 7 17089
imp 17090 89
all 17091
imp 17092 89
* 1 17089
+ 17094 5
= 755 17095
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
imp 17093 17100
imp 17101 89
imp 17102 16647
imp 17087 17103
spec 16904 0 2679
spec 17104 0 17105
spec 655 755 2679
mp 17083 17106 17107
mp 17079 17108 2679
mp 571 2679 17109
= 5 901
imp 17111 89
* 601 755
s 17113
= 600 17114
imp 17115 89
all 17116
imp 17117 89
* 1 17114
+ 17119 6
= 591 17120
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
imp 17118 17125
imp 17126 89
= 9730 2179
imp 17128 89
all 17129
imp 17130 89
= 400 3878
imp 17132 89
all 17133
imp 17134 89
* 399 591
s 17136
= 7 17137
imp 17138 89
all 17139
imp 17140 89
* 1 17137
+ 17142 5
= 901 17143
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 17141 17148
imp 17149 89
* 399 142
s 17151
= 7 17152
imp 17153 89
all 17154
imp 17155 89
* 1 17152
+ 17157 5
= 755 17158
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 17156 17163
imp 17164 89
imp 17150 17165
imp 17135 17166
imp 1075 16901
imp 9972 17168
all 17169
spec 17170 6 2679
spec 17167 208 17171
= 400 6
imp 17173 89
all 17174
imp 17175 89
imp 2706 17176
spec 190 6 2679
spec 17177 901 17178
mp 2075 17179 2679
mp 17131 17172 17180
imp 2126 17127
= 7 17114
imp 17183 89
all 17184
imp 17185 89
+ 17119 5
= 591 17187
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
imp 17186 17192
imp 17193 89
imp 2128 17194
imp 17195 89
imp 17182 17196
* 394 591
s 17198
= 7 17199
imp 17200 89
all 17201
imp 17202 89
* 1 17199
+ 17204 5
= 901 17205
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
imp 17203 17210
imp 17211 89
imp 3485 1330
all 17213
= 600 17137
imp 17215 89
all 17216
imp 17217 89
+ 17142 6
= 901 17219
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 17218 17224
imp 17225 89
imp 17214 17226
imp 17214 89
imp 17228 17150
imp 17229 89
imp 17227 17230
imp 17231 89
imp 17212 17232
imp 13212 17233
* 601 901
s 17235
= 600 17236
imp 17237 89
all 17238
imp 17239 89
* 1 17236
+ 17241 6
= 1066 17242
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
imp 17240 17247
imp 17248 89
imp 3867 17249
= 7 17236
imp 17251 89
all 17252
imp 17253 89
+ 17241 5
= 1066 17255
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 17254 17260
imp 17261 89
imp 3869 17262
imp 17263 89
imp 17250 17264
imp 17265 89
imp 1075 17266
imp 3791 17267
all 17268
spec 17269 5 2679
spec 17234 1 17270
mp 2075 17271 2679
all 17170
imp 10110 1109
all 17274
all 17275
= 480 3878
imp 17277 89
all 17278
imp 17279 89
imp 1001 17212
imp 17280 17281
imp 17276 17282
s 2952
= 184 17284
imp 17285 89
all 17286
imp 17287 89
* 183 1099
s 17289
= 7 17290
imp 17291 89
all 17292
imp 17293 89
* 1 17290
+ 17295 5
= 1916 17296
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 17294 17301
imp 17302 89
imp 17303 1075
imp 17288 17304
all 17305
all 17306
imp 16901 1075
imp 9972 17308
imp 17307 17309
all 17310
* 183 1916
s 17312
= 7 17313
imp 17314 89
all 17315
imp 17316 89
* 1 17313
+ 17318 5
= 2076 17319
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
imp 17317 17324
imp 17325 89
imp 17326 1108
imp 894 17327
all 17328
all 17329
imp 910 1108
imp 1116 17331
imp 17330 17332
all 17333
all 17334
* 183 2076
s 17336
= 7 17337
imp 17338 89
all 17339
imp 17340 89
* 1 17337
+ 17342 5
= 2952 17343
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
imp 17341 17348
imp 17349 89
= 1916 903
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
imp 900 17355
imp 17356 89
imp 17350 17357
imp 894 17358
all 17359
all 17360
= 1066 1020
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
imp 1018 17366
imp 17367 89
imp 17368 17303
imp 1116 17369
imp 17361 17370
all 17371
all 17372
all 17373
* 183 2952
s 17375
= 7 17376
imp 17377 89
all 17378
imp 17379 89
* 1 17376
+ 17381 5
= 3028 17382
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
imp 17380 17387
imp 17388 89
imp 17389 910
imp 894 17390
all 17391
all 17392
imp 1123 17326
imp 1116 17394
imp 17393 17395
all 17396
all 17397
all 17398
all 17399
= 3111 1101
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
imp 1098 17405
imp 17406 89
imp 17407 910
imp 894 17408
all 17409
all 17410
= 2952 903
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 900 17416
imp 17417 89
imp 1123 17418
imp 1116 17419
imp 17411 17420
all 17421
all 17422
all 17423
all 17424
all 17425
spec 1132 755 2679
spec 17426 142 17427
spec 17400 127 17428
spec 17374 17 17429
spec 17335 1379 17430
spec 17311 5 17431
spec 17283 1 17432
mp 17273 17433 2679
mp 2183 17434 2679
mp 590 17435 2679
mp 16901 17272 17436
mp 17182 2679 2679
intro 17438
intro 17439
mp 17197 17437 17440
intro 17441
dne 17442
mp 2126 17443 2679
mp 17127 17181 17444
intro 17445
mp 2127 2679 17446
spec 17167 1 17171
mp 17131 17448 17180
mp 17195 2679 2679
intro 17450
intro 17451
mp 17197 17437 17452
intro 17453
dne 17454
mp 2128 17455 2679
mp 17194 17449 17456
intro 17457
mp 2129 17447 17458
intro 17459
intro 17460
= 25 1066
imp 17462 89
all 17463
imp 17464 89
imp 1703 2706
imp 136 17466
spec 225 5 2679
spec 17467 901 17468
spec 4925 901 4926
mp 2183 17470 2679
mp 17465 17469 17471
mp 17112 17472 2679
mp 2075 17461 17473
mp 2132 2679 17474
intro 17475
imp 3485 1427
all 17477
* 599 142
s 17479
= 9730 17480
imp 17481 89
all 17482
imp 17483 89
* 1 17480
+ 17485 183
= 755 17486
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 17484 17491
imp 17492 89
imp 17478 17493
imp 17478 89
= 184 17480
imp 17496 89
all 17497
imp 17498 89
+ 17485 17
= 755 17500
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
imp 17499 17505
imp 17506 89
imp 17495 17507
imp 17508 89
imp 17494 17509
imp 17510 89
subst 515 5 901 2679 5395
imp 2124 259
imp 3485 17513
all 17514
* 10114 142
s 17516
= 600 17517
imp 17518 89
all 17519
imp 17520 89
* 1 17517
+ 17522 6
= 755 17523
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 17521 17528
imp 17529 89
imp 17515 17530
imp 17515 89
= 7 17517
imp 17533 89
all 17534
imp 17535 89
+ 17522 5
= 755 17537
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
imp 17536 17542
imp 17543 89
imp 17532 17544
imp 17545 89
imp 17531 17546
imp 17547 89
* 2179 127
s 17549
= 7 17550
imp 17551 89
all 17552
imp 17553 89
* 1 17550
+ 17555 5
= 142 17556
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
imp 17554 17561
imp 17562 89
= 3804 17550
imp 17564 89
all 17565
imp 17566 89
+ 17555 901
= 142 17568
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 17567 17573
imp 17574 89
+ 2179 1
* 3878 142
s 17577
= 17576 17578
imp 17579 89
all 17580
imp 17581 89
* 1 17578
+ 17583 1066
= 755 17584
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
imp 17582 17589
imp 17590 89
= 7 17578
imp 17592 89
all 17593
imp 17594 89
+ 17583 5
= 755 17596
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
imp 17595 17601
imp 17602 89
imp 17603 13520
imp 17591 17604
* 9968 755
s 17606
= 184 17607
imp 17608 89
all 17609
imp 17610 89
* 1 17607
+ 17612 17
= 591 17613
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 17611 17618
imp 17619 89
= 7 17607
imp 17621 89
all 17622
imp 17623 89
+ 17612 5
= 591 17625
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
imp 17624 17630
imp 17631 89
imp 17632 119
imp 17620 17633
all 17634
= 184 17199
imp 17636 89
all 17637
imp 17638 89
+ 17204 17
= 901 17640
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
imp 17639 17645
imp 17646 89
imp 17212 119
imp 17647 17648
all 17649
all 17650
= 1066 845
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
imp 843 17656
imp 17657 89
= 1066 994
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
imp 993 17663
imp 17664 89
imp 17665 119
imp 17658 17666
all 17667
all 17668
all 17669
spec 1007 127 2679
spec 17670 17 17671
spec 17651 901 17672
spec 17635 591 17673
spec 17605 1 17674
* 2179 755
s 17676
= 3804 17677
imp 17678 89
all 17679
imp 17680 89
* 1 17677
+ 17682 901
= 591 17683
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
imp 17681 17688
imp 17689 89
= 17576 2179
imp 17691 89
all 17692
imp 17693 89
+ 3878 1
= 17695 3878
imp 17696 89
all 17697
imp 17698 89
* 3878 591
s 17700
= 7 17701
imp 17702 89
all 17703
imp 17704 89
* 1 17701
+ 17706 5
= 901 17707
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
imp 17705 17712
imp 17713 89
imp 17714 17603
imp 17699 17715
spec 17170 901 2679
spec 17716 591 17717
spec 107 1379 2679
mp 17694 17718 17719
mp 17690 17720 2679
mp 17575 17675 17721
= 184 808
imp 17723 89
all 17724
imp 17725 89
* 1 808
+ 17727 17
= 755 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17726 17733
imp 17734 89
subst 17735 5 901 2679 2679
mp 17563 17722 17736
subst 17548 591 1 17737 2679
subst 17511 901 5 17512 17738
mp 2132 2679 17739
intro 17740
mp 17112 17476 17741
intro 17742
dne 17743
intro 17744
intro 17745
gen 17746
gen 17747
mp 2217 2679 17748
mp 16876 17749 2679
intro 17750
mp 16879 17110 17751
intro 17752
mp 16882 17067 17753
intro 17754
mp 17065 17066 17755
intro 17756
intro 17757
mp 17003 2679 15605
mp 10289 2679 2679
intro 17760
dne 17761
intro 17762
mp 17016 17759 17763
intro 17764
mp 17019 17758 17765
intro 17766
mp 16905 2679 2679
intro 17768
intro 17769
mp 16907 2679 17770
intro 17771
dne 17772
mp 16905 17767 17773
intro 17774
mp 16876 2679 2679
intro 17776
intro 17777
mp 16907 2679 17778
intro 17779
dne 17780
mp 16876 17775 17781
intro 17782
mp 16908 17783 2679
mp 17002 2679 17784
intro 17785
gen 17786
mp 16910 2679 17787
intro 17788
dne 17789
mp 16977 2679 17790
intro 17791
gen 17792
mp 16913 16952 17793
intro 17794
dne 17795
intro 17796
mp 1055 2679 2679
intro 17798
intro 17799
mp 1151 2679 17800
intro 17801
dne 17802
mp 1055 17797 17803
intro 17804
mp 1149 2679 2679
intro 17806
intro 17807
mp 1151 2679 17808
intro 17809
dne 17810
mp 1149 17805 17811
intro 17812
mp 1152 2679 2679
intro 17814
intro 17815
mp 1154 2679 17816
intro 17817
dne 17818
mp 1152 17813 17819
intro 17820
mp 1154 2679 16599
intro 17822
dne 17823
mp 571 17821 17824
intro 17825
mp 1155 17826 2679
mp 16888 2679 17827
intro 17828
gen 17829
mp 1157 2679 17830
intro 17831
dne 17832
mp 15673 2679 17833
intro 17834
gen 17835
mp 1160 2679 17836
intro 17837
dne 17838
intro 17839
intro 17840
gen 17841
gen 17842
gen 17843
mp 1234 16863 17844
intro 17845
imp 17015 89
imp 2217 17847
imp 17848 89
imp 17849 89
imp 571 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 17015 16906
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
all 17864
spec 16926 17 16951
= 3572 5303
imp 17867 89
all 17868
imp 17869 89
+ 5308 591
= 17 17871
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
imp 17870 17876
imp 17877 89
imp 17878 89
imp 5300 17879
imp 17880 89
imp 17881 89
imp 571 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
= 3804 9978
imp 17891 89
all 17892
imp 17893 89
+ 9983 901
= 17 17895
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 17894 17900
imp 17901 89
imp 17902 89
imp 9975 17903
imp 17904 89
imp 17905 89
imp 571 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
= 127 17871
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 17870 17919
imp 17920 89
imp 17921 89
imp 17049 17922
imp 17923 89
imp 17924 89
imp 17026 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
spec 17912 5 2679
spec 17928 1 2679
mp 17015 17749 2679
intro 17933
mp 17849 17110 17934
intro 17935
mp 17852 17932 17936
intro 17937
mp 17930 17931 17938
intro 17939
intro 17940
mp 17003 2679 17763
mp 17016 17942 15605
intro 17943
mp 17019 17941 17944
intro 17945
mp 17859 2679 17770
intro 17947
dne 17948
mp 16905 17946 17949
intro 17950
mp 17015 2679 2679
intro 17952
intro 17953
mp 17859 2679 17954
intro 17955
dne 17956
mp 17015 17951 17957
intro 17958
mp 17860 17959 2679
mp 17914 2679 17960
intro 17961
gen 17962
mp 17862 2679 17963
intro 17964
dne 17965
mp 17890 2679 17966
intro 17967
gen 17968
mp 17865 17866 17969
intro 17970
dne 17971
intro 17972
mp 1055 17973 17803
intro 17974
mp 1149 17975 17811
intro 17976
mp 1152 17977 17819
intro 17978
mp 571 17979 17824
intro 17980
mp 1155 17981 2679
mp 17858 2679 17982
intro 17983
gen 17984
mp 1157 2679 17985
intro 17986
dne 17987
mp 5257 2679 17988
intro 17989
gen 17990
mp 1160 2679 17991
intro 17992
dne 17993
intro 17994
intro 17995
gen 17996
gen 17997
gen 17998
mp 1205 17846 17999
intro 18000
* 394 901
s 18002
= 7 18003
imp 18004 89
all 18005
imp 18006 89
* 1 18003
+ 18008 5
= 1066 18009
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
imp 18007 18014
imp 18015 89
imp 18016 89
all 18017
imp 1108 89
all 18019
imp 18020 89
= 1916 583
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
imp 581 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
all 18031
spec 727 591 2679
spec 18032 755 18033
spec 18021 5 18034
= 184 18003
imp 18036 89
all 18037
imp 18038 89
+ 18008 17
= 1066 18040
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
imp 18039 18045
imp 18046 89
* 434 1066
s 18048
= 7 18049
imp 18050 89
all 18051
imp 18052 89
* 1 18049
+ 18054 5
= 1099 18055
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
imp 18053 18060
imp 18061 89
* 434 591
s 18063
= 184 18064
imp 18065 89
all 18066
imp 18067 89
* 1 18064
+ 18069 17
= 901 18070
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 18068 18075
imp 18076 89
= 7 18064
imp 18078 89
all 18079
imp 18080 89
+ 18069 5
= 901 18082
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
imp 18081 18087
imp 18088 89
imp 18089 119
imp 18077 18090
s 6272
= 184 18092
imp 18093 89
all 18094
imp 18095 89
* 1 18092
+ 18097 17
= 1066 18098
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 18096 18103
imp 18104 89
= 7 18092
imp 18106 89
all 18107
imp 18108 89
+ 18097 5
= 1066 18110
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
imp 18109 18115
imp 18116 89
imp 18117 119
imp 18105 18118
all 18119
* 394 1066
s 18121
= 184 18122
imp 18123 89
all 18124
imp 18125 89
* 1 18122
+ 18127 17
= 1099 18128
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
imp 18126 18133
imp 18134 89
= 7 18122
imp 18136 89
all 18137
imp 18138 89
+ 18127 5
= 1099 18140
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
imp 18139 18145
imp 18146 89
imp 18147 119
imp 18135 18148
all 18149
all 18150
= 1916 845
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
imp 843 18156
imp 18157 89
= 1916 994
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
imp 993 18163
imp 18164 89
imp 18165 119
imp 18158 18166
all 18167
all 18168
all 18169
spec 1007 755 2679
spec 18170 142 18171
spec 18151 17 18172
spec 18120 1 18173
spec 18091 5 18174
= 480 142
imp 18176 89
all 18177
imp 18178 89
= 435 755
imp 18180 89
all 18181
imp 18182 89
imp 18062 18089
imp 18183 18184
imp 1059 17304
all 18186
spec 18187 17 2679
spec 18185 1 18188
mp 18179 18189 2679
mp 18016 18190 2679
mp 16236 18175 18191
mp 16444 18192 2679
subst 18062 1 5 18193 2679
mp 18047 2679 18194
intro 18195
gen 18196
mp 18018 18035 18197
intro 18198
dne 18199
intro 18200
intro 18201
intro 18202
gen 18203
gen 18204
gen 18205
gen 18206
gen 18207
gen 18208
gen 18209
mp 1133 18001 18210
intro 18211
imp 754 258
imp 302 18213
all 18214
+ 755 17
+ 18216 1
= 18217 5
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 18215 18222
imp 18223 89
imp 18224 89
imp 302 18225
imp 18226 89
imp 18227 89
all 18228
+ 6607 1
= 18230 5
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
imp 679 18235
imp 18236 89
imp 18237 89
imp 302 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
spec 689 128 2679
spec 18243 5 18244
imp 1108 590
imp 1286 18246
all 18247
all 18248
imp 18249 89
imp 1360 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 1075 1027
imp 1059 18259
all 18260
all 18261
imp 18262 89
all 18263
= 8 755
imp 18265 89
all 18266
imp 18267 89
imp 18268 258
imp 302 18269
all 18270
imp 1108 1027
imp 1286 18272
all 18273
all 18274
imp 18275 89
all 18276
imp 18277 89
imp 9751 18278
imp 18271 18279
imp 302 18280
= 14773 5
imp 18282 89
all 18283
imp 18284 89
imp 17303 1027
imp 894 18286
all 18287
all 18288
imp 18289 89
all 18290
imp 18291 89
imp 18285 18292
imp 679 18293
imp 302 18294
all 18295
= 2076 903
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
imp 900 18301
imp 18302 89
imp 18303 1027
imp 894 18304
all 18305
all 18306
imp 18307 89
all 18308
imp 18309 89
imp 16315 18310
imp 679 18311
imp 302 18312
all 18313
all 18314
spec 1040 142 2679
spec 18315 127 18316
spec 18296 17 18317
spec 18281 1 18318
mp 302 18319 2679
mp 18215 18320 2679
= 7260 18216
imp 18322 89
all 18323
imp 18324 89
= 7272 6607
imp 18326 89
all 18327
imp 18328 89
imp 18234 9751
imp 18329 18330
= 14773 17
imp 18332 89
all 18333
imp 18334 89
imp 123 18285
imp 18335 18336
all 18337
spec 140 142 2679
spec 18338 7331 18339
spec 18331 1 18340
= 7331 7331
spec 18323 5 2679
refl 7331
law 18344
mp 18342 18343 18345
intro 18346
mp 18325 18341 18347
mp 18221 18348 2679
mp 15120 18321 18349
imp 17303 590
imp 2075 18351
all 18352
all 18353
imp 18354 89
imp 4542 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
* 940 127
s 18364
= 435 18365
imp 18366 89
all 18367
imp 18368 89
* 1 18365
+ 18370 142
= 5 18371
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 18369 18376
imp 18377 89
= 142 16894
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
imp 16892 18383
imp 18384 89
= 127 16894
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
imp 16892 18390
imp 18391 89
imp 18385 18392
imp 1286 18393
all 18394
all 18395
imp 18396 89
imp 18378 18397
imp 18398 89
imp 18399 89
all 18400
imp 18268 510
imp 302 18402
all 18403
imp 13396 880
imp 302 18405
all 18406
* 1165 142
s 18408
= 184 18409
imp 18410 89
all 18411
imp 18412 89
* 1 18409
+ 18414 17
= 5 18415
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
imp 18413 18420
imp 18421 89
= 755 903
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
imp 900 18427
imp 18428 89
imp 18429 917
imp 2075 18430
all 18431
all 18432
imp 18433 89
imp 18422 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 676 18439
imp 18407 18440
imp 876 18441
imp 676 759
imp 302 18443
all 18444
= 5 16437
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
imp 16436 18450
imp 18451 89
= 591 1068
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
imp 1065 18457
imp 18458 89
= 127 1068
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 1065 18464
imp 18465 89
imp 18459 18466
imp 894 18467
all 18468
all 18469
imp 18470 89
imp 18452 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 754 18476
imp 18445 18477
imp 750 18478
all 18479
spec 933 1 2679
spec 932 5 18481
spec 18480 127 18482
spec 18442 17 18483
mp 443 18484 2679
mp 18404 18485 2679
= 18230 17
imp 18487 89
all 18488
imp 18489 89
= 128 6607
imp 18491 89
all 18492
imp 18493 89
= 143 6610
imp 18495 89
all 18496
imp 18497 89
+ 6610 1
= 18499 5
imp 18500 89
all 18501
imp 18502 89
imp 18503 1012
imp 18498 18504
imp 123 15120
imp 15049 18506
all 18507
spec 140 17 2679
spec 18508 18216 18509
spec 18505 5 18510
+ 17 755
= 18512 18216
spec 18492 755 2679
spec 5695 755 5696
mp 18513 18514 18515
intro 18516
mp 18494 18511 18517
mp 18490 18518 2679
mp 132 18486 18519
imp 17326 590
imp 3757 18521
all 18522
all 18523
imp 18524 89
imp 3775 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
spec 18531 1 2679
imp 1108 18392
imp 1286 18535
all 18536
all 18537
imp 18538 89
imp 18378 18539
imp 18540 89
spec 18358 17 2679
mp 18378 2679 2679
= 755 17205
imp 18544 89
all 18545
imp 18546 89
imp 18547 89
imp 17203 18548
imp 18549 89
= 142 17205
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 17203 18555
imp 18556 89
imp 18550 18557
imp 13187 18558
= 755 1068
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
imp 1065 18564
imp 18565 89
imp 18459 18566
imp 3757 18567
all 18568
spec 18569 5 2679
spec 18559 1 18570
mp 1286 18571 2679
* 394 1099
s 18573
= 7 18574
imp 18575 89
all 18576
imp 18577 89
* 1 18574
+ 18579 5
= 1916 18580
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
imp 18578 18585
imp 18586 89
imp 18587 18550
imp 13187 18588
imp 17326 18459
imp 3757 18590
all 18591
spec 18592 5 2679
spec 18589 1 18593
mp 1286 18594 2679
mp 1108 18595 2679
mp 18385 18572 18596
intro 18597
intro 18598
gen 18599
gen 18600
mp 18538 18543 18601
intro 18602
mp 18541 18542 18603
intro 18604
mp 18360 18534 18605
intro 18606
intro 18607
mp 18396 2679 2679
intro 18609
intro 18610
mp 18398 2679 18611
intro 18612
dne 18613
mp 18396 18608 18614
intro 18615
intro 18543
intro 18617
mp 18398 2679 18618
intro 18619
dne 18620
mp 18378 18616 18621
intro 18622
mp 18399 18623 2679
mp 18533 2679 18624
intro 18625
gen 18626
mp 18401 18520 18627
intro 18628
dne 18629
mp 18363 2679 18630
intro 18631
gen 18632
mp 18264 18350 18633
intro 18634
dne 18635
intro 18636
mp 18221 2679 2679
intro 18638
intro 18639
mp 18223 2679 18640
intro 18641
dne 18642
mp 18221 18637 18643
intro 18644
mp 18215 2679 2679
intro 18646
intro 18647
mp 18223 2679 18648
intro 18649
dne 18650
mp 18215 18645 18651
intro 18652
mp 18224 2679 2679
intro 18654
intro 18655
mp 18226 2679 18656
intro 18657
dne 18658
mp 18224 18653 18659
intro 18660
mp 302 2679 2679
intro 18662
intro 18663
mp 18226 2679 18664
intro 18665
dne 18666
mp 302 18661 18667
intro 18668
mp 18227 18669 2679
mp 18258 2679 18670
intro 18671
gen 18672
mp 18229 18245 18673
intro 18674
dne 18675
gen 18676
gen 18677
gen 18678
gen 18679
mp 1092 18212 18680
intro 18681
imp 1075 18392
imp 1745 18683
all 18684
all 18685
imp 18686 89
all 18687
imp 18688 89
imp 676 18689
all 18690
spec 18690 5 2679
mp 12371 18692 12397
intro 18693
= 184 434
imp 18695 89
all 18696
imp 18697 89
imp 18698 18683
all 18699
all 18700
imp 18701 89
all 18702
imp 18703 89
imp 806 18704
imp 18690 18705
all 18706
= 2 17
imp 18708 89
all 18709
imp 18710 89
imp 575 1028
all 18712
all 18713
imp 18714 89
all 18715
imp 18716 89
imp 18711 18717
ind 18690
= 0 583
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
imp 581 18724
imp 18725 89
imp 16901 18726
imp 575 18727
all 18728
all 18729
spec 18715 0 2679
= 184 17
imp 18732 89
all 18733
imp 18734 89
spec 196 5 2679
= 480 0
imp 18737 89
all 18738
imp 18739 89
imp 112 2706
imp 18740 18741
spec 16324 0 16325
spec 18742 5 18743
mp 575 18744 2679
spec 112 5 2679
mp 18711 18745 18746
mp 18735 18736 18747
intro 18748
dne 18749
intro 18750
intro 18751
gen 18752
gen 18753
mp 18730 18731 18754
intro 18755
intro 18756
mp 18718 18719 18757
mp 676 2679 2679
= 184 940
imp 18760 89
all 18761
imp 18762 89
imp 1108 917
imp 18763 18764
all 18765
all 18766
imp 18767 89
all 18768
imp 18769 89
imp 17212 89
all 18771
imp 1075 89
all 18773
imp 18774 89
= 1099 583
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
imp 581 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
all 18785
spec 727 755 2679
spec 18786 142 18787
spec 18775 5 18788
imp 17303 18466
imp 1169 18790
all 18791
all 18792
imp 18793 89
all 18794
imp 18795 89
= 184 6397
imp 18797 89
all 18798
imp 18799 89
* 1 6397
+ 18801 17
= 5 18802
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
imp 18800 18807
imp 18808 89
imp 18566 18466
imp 1059 18810
all 18811
all 18812
imp 18813 89
imp 18809 18814
imp 18815 89
imp 18816 89
all 18817
imp 18268 595
imp 302 18819
all 18820
* 940 591
s 18822
= 184 18823
imp 18824 89
all 18825
imp 18826 89
* 1 18823
+ 18828 17
= 5 18829
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 18827 18834
imp 18835 89
= 591 1101
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 1098 18841
imp 18842 89
= 127 1101
imp 18844 89
all 18845
imp 18846 89
imp 18847 89
imp 1098 18848
imp 18849 89
imp 18843 18850
imp 1286 18851
all 18852
all 18853
imp 18854 89
imp 18836 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 18268 18860
imp 18821 18861
imp 12552 18862
imp 676 1243
imp 302 18864
all 18865
= 5 18040
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
imp 18039 18871
imp 18872 89
= 901 17296
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
imp 17294 18878
imp 18879 89
= 127 17296
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
imp 17294 18885
imp 18886 89
imp 18880 18887
imp 894 18888
all 18889
all 18890
imp 18891 89
imp 18873 18892
imp 18893 89
imp 18894 89
all 18895
imp 18896 89
imp 13396 18897
imp 18866 18898
imp 2899 18899
all 18900
= 1066 903
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
imp 900 18906
imp 18907 89
imp 18908 917
imp 894 18909
all 18910
all 18911
imp 18912 89
imp 890 18913
imp 18914 89
imp 18915 89
all 18916
imp 18917 89
imp 676 18918
imp 883 18919
imp 876 18920
all 18921
all 18922
spec 933 5 2679
spec 18923 127 18924
spec 18901 17 18925
spec 18863 1 18926
mp 750 18927 2679
= 8 901
imp 18929 89
all 18930
imp 18931 89
imp 18932 595
imp 302 18933
spec 18934 1 2679
mp 302 18935 2679
= 143 591
imp 18937 89
all 18938
imp 18939 89
imp 15120 123
imp 12477 18941
spec 140 1 2679
spec 139 127 18943
spec 18942 755 18944
mp 754 18945 2679
mp 18940 18946 2679
mp 13396 18936 18947
intro 18948
intro 18949
gen 18950
mp 762 18928 18951
= 14773 142
imp 18953 89
all 18954
imp 18955 89
imp 16315 123
imp 17465 18957
spec 139 591 18943
spec 18958 127 18959
* 434 901
s 18961
= 7 18962
imp 18963 89
all 18964
imp 18965 89
* 1 18962
+ 18967 5
= 1066 18968
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
imp 18966 18973
imp 18974 89
= 8 1066
imp 18976 89
all 18977
imp 18978 89
imp 18975 18979
= 8 1099
imp 18981 89
all 18982
imp 18983 89
imp 1108 18984
all 18985
= 8 1916
imp 18987 89
all 18988
imp 18989 89
imp 18028 18990
all 18991
all 18992
spec 938 591 2679
spec 18993 755 18994
spec 18986 17 18995
spec 18980 1 18996
mp 17212 18997 2679
mp 18932 18960 18998
mp 18956 18999 2679
mp 754 18952 19000
imp 17326 18850
imp 1383 19002
all 19003
all 19004
imp 19005 89
all 19006
imp 19007 89
spec 19006 1 2679
= 5 755
imp 19010 89
= 480 901
imp 19012 89
all 19013
imp 19014 89
= 591 18140
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
imp 18139 19020
imp 19021 89
= 142 18140
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 18139 19027
imp 19028 89
imp 19022 19029
imp 19015 19030
= 755 17296
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 17294 19036
imp 19037 89
imp 18880 19038
imp 2075 19039
all 19040
spec 19041 5 2679
spec 19031 1 19042
mp 1059 19043 2679
* 394 1916
s 19045
= 7 19046
imp 19047 89
all 19048
imp 19049 89
* 1 19046
+ 19051 5
= 2076 19052
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
imp 19050 19057
imp 19058 89
imp 19059 19022
imp 19015 19060
imp 17350 18880
imp 2075 19062
all 19063
spec 19064 5 2679
spec 19061 1 19065
mp 1059 19066 2679
mp 17303 19067 2679
mp 18566 19044 19068
intro 19069
spec 17467 755 17468
spec 4925 755 4926
mp 1169 19072 2679
mp 12482 19071 19073
mp 19011 19074 2679
mp 1059 19070 19075
mp 18466 2679 19076
intro 19077
* 6 1066
s 19079
= 184 19080
imp 19081 89
all 19082
imp 19083 89
* 1 19080
+ 19085 17
= 142 19086
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
imp 19084 19091
imp 19092 89
subst 515 5 755 2679 5395
* 1165 1099
s 19095
= 7 19096
imp 19097 89
all 19098
imp 19099 89
* 1 19096
+ 19101 5
= 1916 19102
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
imp 19100 19107
imp 19108 89
* 1379 1066
s 19110
= 7 19111
imp 19112 89
all 19113
imp 19114 89
* 1 19111
+ 19116 5
= 142 19117
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
imp 19115 19122
imp 19123 89
= 435 19096
imp 19125 89
all 19126
imp 19127 89
+ 19101 142
= 1916 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19128 19134
imp 19135 89
* 1379 1916
s 19137
= 2970 19138
imp 19139 89
all 19140
imp 19141 89
* 1 19138
+ 19143 755
= 2076 19144
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
imp 19142 19149
imp 19150 89
= 7 19138
imp 19152 89
all 19153
imp 19154 89
+ 19143 5
= 2076 19156
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
imp 19155 19161
imp 19162 89
imp 19163 15140
imp 19151 19164
* 2179 2076
s 19166
= 184 19167
imp 19168 89
all 19169
imp 19170 89
* 1 19167
+ 19172 17
= 2952 19173
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
imp 19171 19178
imp 19179 89
= 7 19167
imp 19181 89
all 19182
imp 19183 89
+ 19172 5
= 2952 19185
imp 19186 89
all 19187
imp 19188 89
imp 19189 89
imp 19184 19190
imp 19191 89
imp 19192 119
imp 19180 19193
all 19194
* 394 2952
s 19196
= 184 19197
imp 19198 89
all 19199
imp 19200 89
* 1 19197
+ 19202 17
= 3028 19203
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
imp 19201 19208
imp 19209 89
= 7 19197
imp 19211 89
all 19212
imp 19213 89
+ 19202 5
= 3028 19215
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
imp 19214 19220
imp 19221 89
imp 19222 119
imp 19210 19223
all 19224
all 19225
= 3111 845
imp 19227 89
all 19228
imp 19229 89
imp 19230 89
imp 843 19231
imp 19232 89
= 3111 994
imp 19234 89
all 19235
imp 19236 89
imp 19237 89
imp 993 19238
imp 19239 89
imp 19240 119
imp 19233 19241
all 19242
all 19243
all 19244
spec 1007 1099 2679
spec 19245 1066 19246
spec 19226 755 19247
spec 19195 127 19248
spec 19165 1 19249
mp 19136 19250 2679
mp 19109 19251 2679
subst 19124 127 1 19252 2679
intro 19253
* 6 1916
s 19255
= 184 19256
imp 19257 89
all 19258
imp 19259 89
* 1 19256
+ 19261 17
= 2076 19262
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
imp 19260 19267
imp 19268 89
subst 2923 755 5 19094 2938
subst 19269 5 755 19270 2679
mp 19109 19254 19271
subst 19093 755 5 19094 19272
mp 18466 2679 19273
intro 19274
mp 19011 19078 19275
intro 19276
dne 19277
intro 19278
intro 19279
gen 19280
gen 19281
mp 18793 19009 19282
intro 19283
intro 19284
mp 18813 2679 2679
intro 19286
intro 19287
mp 18815 2679 19288
intro 19289
dne 19290
mp 18813 19285 19291
intro 19292
mp 18809 2679 2679
intro 19294
intro 19295
mp 18815 2679 19296
intro 19297
dne 19298
mp 18809 19293 19299
intro 19300
mp 18816 19301 2679
mp 19008 2679 19302
intro 19303
gen 19304
mp 18818 19001 19305
intro 19306
dne 19307
mp 18796 2679 19308
intro 19309
gen 19310
mp 18772 18789 19311
intro 19312
dne 19313
mp 18770 2679 19314
intro 19315
gen 19316
mp 18688 18759 19317
intro 19318
dne 19319
intro 19320
= 25 183
imp 19322 89
all 19323
imp 19324 89
imp 201 123
imp 19325 19326
spec 139 208 18943
spec 19327 17 19328
mp 117 19329 9863
mp 806 19330 2679
mp 676 19321 19331
intro 19332
intro 19333
gen 19334
mp 18707 18758 19335
mp 18691 18694 19336
intro 19337
intro 19338
intro 19339
gen 19340
gen 19341
gen 19342
gen 19343
mp 1041 18682 19344
intro 19345
+ 853 5
= 19347 755
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 993 19352
imp 19353 89
+ 853 17
= 19355 755
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 843 19360
imp 19361 89
= 480 6397
imp 19363 89
all 19364
imp 19365 89
* 6397 1
+ 19367 127
= 19368 591
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
imp 19366 19373
imp 19374 89
= 7 6397
imp 19376 89
all 19377
imp 19378 89
+ 19367 5
= 19380 591
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
imp 19379 19385
imp 19386 89
imp 19387 1702
imp 19375 19388
* 18823 1
+ 19390 17
= 19391 901
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
imp 18827 19396
imp 19397 89
= 7 18823
imp 19399 89
all 19400
imp 19401 89
+ 19390 5
= 19403 901
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
imp 19402 19408
imp 19409 89
imp 19410 119
imp 19398 19411
all 19412
= 964 1066
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
imp 963 19418
imp 19419 89
= 696 1066
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
imp 694 19425
imp 19426 89
imp 19427 119
imp 19420 19428
all 19429
all 19430
spec 983 142 2679
spec 19431 576 19432
spec 19413 5 19433
spec 19389 1 19434
+ 18801 5
= 591 19436
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
imp 19379 19441
imp 19442 89
imp 19443 19387
* 896 1
+ 19445 5
= 19446 901
imp 19447 89
all 19448
imp 19449 89
imp 19450 89
imp 900 19451
imp 19452 89
imp 910 19453
all 19454
= 1066 583
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
imp 581 19460
imp 19461 89
= 710 1066
imp 19463 89
all 19464
imp 19465 89
imp 19466 89
imp 581 19467
imp 19468 89
imp 19462 19469
all 19470
all 19471
spec 988 142 2679
spec 19472 127 19473
spec 19455 17 19474
spec 19444 5 19475
mp 852 19476 2679
mp 19362 19435 19477
spec 19444 1 19475
mp 1001 19479 2679
mp 19354 19478 19480
intro 19481
intro 19482
gen 19483
gen 19484
gen 19485
gen 19486
gen 19487
mp 1008 19346 19488
intro 19489
mp 581 2679 2679
intro 19491
intro 19492
mp 589 2679 19493
intro 19494
dne 19495
mp 581 2679 19496
mp 587 2679 2679
intro 19498
intro 19499
mp 589 2679 19500
intro 19501
dne 19502
spec 19357 1 2679
* 811 5
+ 19505 17
= 19506 1
subst 5679 142 583 2679 5685
= 19506 42
= 853 844
spec 66 577 2679
spec 19510 1 19511
refl 710
law 19513
subst 19509 709 582 19512 19514
subst 19507 583 142 19508 19515
mp 711 19504 19516
intro 19517
mp 19359 2679 19518
intro 19519
gen 19520
mp 586 19503 19521
intro 19522
dne 19523
mp 714 19497 19524
intro 19525
intro 19526
gen 19527
gen 19528
gen 19529
gen 19530
mp 989 19490 19531
intro 19532
imp 950 89
all 19534
+ 945 17
= 946 19536
= 7573 5694
= 142 127
imp 19538 19539
spec 13515 17 13516
spec 19540 945 19541
+ 16061 142
= 19543 1
= 591 1
* 940 1
+ 19546 127
+ 16061 127
= 19547 19548
imp 676 1702
imp 136 19550
spec 229 5 2679
spec 19551 1 19552
= 480 940
imp 19554 89
all 19555
imp 19556 89
= 435 1165
imp 19558 89
all 19559
imp 19560 89
+ 1303 127
= 19562 591
+ 19546 142
= 19564 591
imp 19565 219
imp 19563 19566
imp 19561 19567
= 2970 1379
imp 19569 89
all 19570
imp 19571 89
+ 2094 142
= 19573 901
* 1165 1
+ 19575 755
= 19576 901
imp 19577 219
imp 19574 19578
imp 19572 19579
all 19580
= 3572 2179
imp 19582 89
all 19583
imp 19584 89
+ 3761 755
= 19586 1066
* 1379 1
+ 19588 17
= 19589 1066
imp 19590 219
imp 19587 19591
imp 19585 19592
all 19593
all 19594
= 435 3878
imp 19596 89
all 19597
imp 19598 89
+ 3805 127
= 19600 1099
* 2179 1
+ 19602 17
= 19603 1099
imp 19604 219
imp 19601 19605
imp 19599 19606
all 19607
all 19608
all 19609
all 13446
spec 958 755 2679
spec 19611 142 19612
spec 19610 17 19613
spec 19595 127 19614
spec 19581 1 19615
spec 19568 5 19616
mp 19557 19617 2679
mp 950 19618 2679
mp 947 19619 2679
mp 123 19553 19620
= 2970 1165
imp 19622 89
all 19623
imp 19624 89
= 19543 591
= 19547 591
imp 19627 676
imp 19626 19628
imp 19625 19629
= 3572 1379
imp 19631 89
all 19632
imp 19633 89
+ 2094 755
= 19635 901
+ 19575 142
= 19637 901
imp 19638 219
imp 19636 19639
imp 19634 19640
all 19641
= 3804 2179
imp 19643 89
all 19644
imp 19645 89
+ 3761 591
= 19647 1066
imp 19648 19591
imp 19646 19649
all 19650
all 19651
spec 19610 127 19613
spec 19652 17 19653
spec 19642 5 19654
spec 19630 1 19655
mp 944 19656 2679
mp 947 19657 2679
mp 950 19658 2679
mp 219 19621 19659
subst 515 5 1 19660 5395
subst 261 1 5 19661 4728
refl 19536
law 19663
subst 19549 5 1 19662 19664
= 1 19562
refl 949
law 19667
subst 19666 949 755 2679 19668
subst 19545 949 19536 19665 19669
subst 19544 755 19536 19670 2679
mp 19537 19542 19671
mp 15916 2679 19672
intro 19673
gen 19674
mp 19535 2679 19675
intro 19676
dne 19677
mp 37 2679 19678
intro 19679
gen 19680
mp 967 2679 19681
intro 19682
dne 19683
intro 19684
mp 975 2679 2679
intro 19686
intro 19687
mp 977 2679 19688
intro 19689
dne 19690
mp 975 19685 19691
intro 19692
mp 694 2679 2679
intro 19694
intro 19695
mp 977 2679 19696
intro 19697
dne 19698
mp 694 19693 19699
intro 19700
mp 978 19701 2679
intro 19702
mp 968 2679 2679
intro 19704
intro 19705
mp 970 2679 19706
intro 19707
dne 19708
mp 968 19703 19709
intro 19710
intro 15553
intro 19712
mp 970 2679 19713
intro 19714
dne 19715
mp 963 19711 19716
intro 19717
mp 971 19718 2679
intro 19719
intro 19720
gen 19721
gen 19722
gen 19723
gen 19724
mp 984 19533 19725
intro 19726
s 19543
+ 19728 1
= 19729 19543
imp 19730 89
all 19731
imp 19732 89
spec 196 946 2679
+ 19562 1
= 19735 19543
imp 19736 89
all 19737
imp 19738 89
= 19729 19562
imp 19740 89
all 19741
imp 19742 89
+ 16498 755
s 19744
+ 19745 1
* 1165 17
+ 19747 142
= 19746 19748
imp 19749 89
all 19750
imp 19751 89
+ 19748 1
= 19753 5
imp 19754 89
all 19755
imp 19756 89
= 19746 5
imp 19758 89
all 19759
imp 19760 89
imp 19757 19761
imp 19752 19762
* 1379 142
+ 19764 591
s 19765
+ 19766 1
= 19767 17
imp 19768 89
all 19769
imp 19770 89
= 19767 5
imp 19772 89
all 19773
imp 19774 89
imp 123 19775
imp 19771 19776
all 19777
s 946
spec 140 19779 2679
spec 19778 949 19780
spec 19763 946 19781
+ 16061 940
+ 19783 1
= 19784 19562
imp 19785 89
all 19786
imp 19787 89
= 19729 19783
imp 19789 89
all 19790
imp 19791 89
+ 16498 1165
= 19746 19793
imp 19794 89
all 19795
imp 19796 89
+ 19793 1
= 19798 5
imp 19799 89
all 19800
imp 19801 89
imp 19802 19761
imp 19797 19803
+ 945 434
spec 19778 19805 19780
spec 19804 949 19806
+ 16061 434
+ 19808 1
= 19809 19783
imp 19810 89
all 19811
imp 19812 89
= 19729 19808
imp 19814 89
all 19815
imp 19816 89
+ 16498 940
= 19746 19818
imp 19819 89
all 19820
imp 19821 89
+ 19818 1
= 19823 5
imp 19824 89
all 19825
imp 19826 89
imp 19827 19761
imp 19822 19828
+ 945 394
spec 19778 19830 19780
spec 19829 19805 19831
= 19779 19830
= 19728 1
imp 19834 19761
spec 125 19779 2679
spec 19835 19830 19836
= 1 19808
addS 945 127
law 19839
refl 19830
law 19841
subst 19838 19830 19779 19840 19842
mp 19833 19837 19843
mp 19817 19832 19844
+ 16061 1
= 19846 16061
imp 19847 89
all 19848
imp 19849 89
+ 16498 1
= 19851 16498
imp 19852 89
all 19853
imp 19854 89
+ 16498 5
= 19823 19856
imp 19857 89
all 19858
imp 19859 89
imp 13577 19860
imp 19855 19861
+ 19764 1
= 19863 19764
imp 19864 89
all 19865
imp 19866 89
+ 19764 17
+ 19868 1
+ 19764 5
= 19869 19870
imp 19871 89
all 19872
imp 19873 89
imp 123 19874
imp 19867 19875
all 19876
+ 17676 1
= 19878 127
imp 19879 89
all 19880
imp 19881 89
+ 17676 17
+ 19883 1
= 19884 150
imp 19885 89
all 19886
imp 19887 89
imp 123 19888
imp 19882 19889
all 19890
all 19891
spec 159 945 2679
spec 19892 945 19893
spec 19877 394 19894
spec 19862 434 19895
spec 107 945 2679
mp 19850 19896 19897
mp 944 19898 2679
mp 19813 19845 19899
mp 19792 19807 19900
+ 1303 1
= 19902 19562
imp 19903 89
all 19904
imp 19905 89
= 19784 1303
imp 19907 89
all 19908
imp 19909 89
= 19798 19747
imp 19911 89
all 19912
imp 19913 89
+ 19747 1
= 19915 5
imp 19916 89
all 19917
imp 19918 89
imp 19919 19802
imp 19914 19920
+ 19764 1379
+ 19922 1
= 19923 17
imp 19924 89
all 19925
imp 19926 89
= 19923 5
imp 19928 89
all 19929
imp 19930 89
imp 123 19931
imp 19927 19932
all 19933
spec 140 19805 2679
spec 19934 948 19935
spec 19921 949 19936
* 940 183
+ 19938 1
= 19939 1303
imp 19940 89
all 19941
imp 19942 89
= 19784 19938
imp 19944 89
all 19945
imp 19946 89
* 1165 394
= 19798 19948
imp 19949 89
all 19950
imp 19951 89
+ 19948 1
= 19953 5
imp 19954 89
all 19955
imp 19956 89
imp 19957 19802
imp 19952 19958
* 434 6
spec 19934 19960 19935
spec 19959 948 19961
= 19805 19960
= 19783 1
imp 19964 19802
spec 125 19805 2679
spec 19965 19960 19966
= 1 19938
mulS 434 5
law 19969
refl 19960
law 19971
subst 19968 19960 19805 19970 19972
mp 19963 19967 19973
mp 19947 19962 19974
= 19953 2094
imp 19976 89
all 19977
imp 19978 89
imp 2706 19979
imp 16497 19980
= 3804 1379
imp 19982 89
all 19983
imp 19984 89
* 1379 17
+ 19986 1
= 19987 3761
imp 19988 89
all 19989
imp 19990 89
imp 123 19991
imp 19985 19992
all 19993
= 17576 127
imp 19995 89
all 19996
imp 19997 89
* 2179 17
+ 19999 1
= 20000 163
imp 20001 89
all 20002
imp 20003 89
imp 123 20004
imp 19998 20005
all 20006
all 20007
spec 172 434 2679
spec 20008 434 20009
spec 19994 6 20010
spec 19981 1 20011
mp 16493 20012 16536
mp 201 20013 2679
mp 19943 19975 20014
mp 19910 19937 20015
= 949 949
spec 19904 17 2679
mp 20017 20018 19668
intro 20019
mp 19906 20016 20020
mp 19788 19901 20021
mp 19743 19782 20022
= 949 946
= 19562 1
imp 20025 19757
spec 125 949 2679
spec 20026 946 20027
= 1 19543
refl 946
law 20030
subst 20029 946 755 2679 20031
subst 20025 755 946 20032 2679
mp 20024 20028 20033
mp 19739 20023 20034
mp 19733 19734 20035
intro 20036
imp 219 89
spec 359 1 2679
spec 358 5 20039
mp 20038 20040 2679
mp 201 20037 20041
intro 20042
dne 20043
intro 20044
intro 20045
intro 20046
gen 20047
gen 20048
gen 20049
gen 20050
gen 20051
gen 20052
mp 959 19727 20053
intro 20054
+ 5 582
= 20056 142
spec 12475 582 2679
* 5 811
+ 17 20059
= 20060 1
spec 5721 582 5722
subst 20061 583 142 19508 20062
mp 20057 20058 20063
intro 20064
mp 12477 2679 20065
intro 20066
gen 20067
mp 586 19503 20068
intro 20069
dne 20070
intro 20071
gen 20072
gen 20073
gen 20074
gen 20075
mp 939 20055 20076
intro 20077
s 13470
* 20079 1
* 6397 17
s 20081
= 20080 20082
imp 20083 89
all 20084
imp 20085 89
imp 1654 20086
all 20087
imp 20088 89
all 20089
imp 219 759
imp 302 20091
all 20092
* 6 591
s 20094
* 20095 1
* 17199 17
s 20097
= 20096 20098
imp 20099 89
all 20100
imp 20101 89
imp 806 20102
all 20103
imp 20104 89
all 20105
imp 20106 89
imp 20093 20107
imp 750 20108
spec 825 17 2679
spec 20109 5 20110
mp 876 20111 2679
mp 883 20112 2679
+ 18801 127
= 5 20114
imp 20115 89
all 20116
imp 20117 89
imp 20118 89
imp 19366 20119
imp 20120 89
imp 1075 18466
imp 1059 20122
all 20123
all 20124
imp 20125 89
imp 20121 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
s 19505
* 810 755
+ 20133 17
* 20132 20134
+ 755 20135
= 20136 845
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
imp 843 20141
imp 20142 89
* 18823 127
s 20144
* 18822 901
+ 20146 142
* 20145 20147
+ 901 20148
= 20149 903
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
imp 900 20154
imp 20155 89
imp 910 20156
imp 894 20157
all 20158
all 20159
imp 20160 89
imp 20143 20161
imp 20162 89
s 709
* 576 142
+ 20165 5
* 20164 20166
+ 142 20167
spec 20129 20168 2679
= 25 810
imp 20170 89
all 20171
imp 20172 89
imp 136 4924
spec 190 5 2679
spec 20174 576 20175
= 143 810
imp 20177 89
all 20178
imp 20179 89
imp 15120 136
imp 13388 20181
= 143 17
imp 20183 89
all 20184
imp 20185 89
imp 123 1012
imp 20186 20187
all 20188
spec 140 5 2679
spec 20189 127 20190
spec 20182 576 20191
mp 12391 20192 2679
+ 17088 1
= 20194 810
imp 20195 89
all 20196
imp 20197 89
= 143 17088
imp 20199 89
all 20200
imp 20201 89
* 51 755
= 7260 20203
imp 20204 89
all 20205
imp 20206 89
+ 20203 1
= 20208 5
imp 20209 89
all 20210
imp 20211 89
imp 20212 15120
imp 20207 20213
= 7272 17
imp 20215 89
all 20216
imp 20217 89
imp 123 9751
imp 20218 20219
all 20220
spec 140 127 2679
spec 20221 5699 20222
spec 20214 576 20223
= 127 5699
spec 15141 5699 15142
= 1 17088
spec 56 127 2679
refl 5699
law 20229
subst 20227 5699 127 20228 20230
mp 20225 20226 20231
mp 20202 20224 20232
= 143 142
imp 20234 89
all 20235
imp 20236 89
= 20208 945
imp 20238 89
all 20239
imp 20240 89
imp 15120 20241
imp 13345 20242
= 298 940
imp 20244 89
all 20245
imp 20246 89
+ 4876 1
= 20248 1303
imp 20249 89
all 20250
imp 20251 89
imp 123 20252
imp 20247 20253
all 20254
= 20248 163
imp 20256 89
all 20257
imp 20258 89
imp 123 20259
imp 876 20260
all 20261
all 20262
spec 172 51 2679
spec 20263 183 20264
spec 20255 127 20265
spec 20243 127 20266
spec 655 17 2679
mp 13341 20267 20268
spec 107 127 2679
mp 20237 20269 20270
mp 20198 20233 20271
mp 20180 20193 20272
mp 20173 20176 20273
mp 843 2679 20274
* 1 20166
+ 20276 142
* 20277 577
+ 20278 5
= 20168 20279
spec 20138 20277 2679
s 853
* 20282 20134
+ 755 20283
* 1 20134
+ 20285 755
* 20286 811
+ 20287 17
= 20284 20288
s 19367
* 6396 591
+ 20291 5
* 20290 20292
+ 591 20293
* 1 20292
+ 20295 591
* 20296 6397
+ 20297 5
= 20294 20298
all 20299
s 19390
* 18822 17
+ 20302 5
* 20301 20303
+ 17 20304
* 1 20303
+ 20306 17
* 20307 18823
+ 20308 5
= 20305 20309
all 20310
all 20311
spec 838 576 2679
spec 20312 142 20313
spec 20300 5 20314
spec 20289 1 20315
mp 20280 20281 20316
intro 20317
mp 20140 20275 20318
intro 20319
mp 20143 2679 20320
= 19445 20148
imp 20322 89
all 20323
imp 20324 89
* 18003 1
= 20326 5
imp 20327 89
all 20328
imp 20329 89
+ 1066 5
= 20331 18040
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
imp 18039 20336
imp 20337 89
imp 20330 20338
imp 18047 20339
+ 20291 127
* 20082 20341
= 184 18049
imp 20343 89
all 20344
imp 20345 89
+ 18054 17
= 1099 20347
imp 20348 89
all 20349
imp 20350 89
imp 20351 89
imp 20346 20352
imp 20353 89
* 18049 1
= 20355 5
imp 20356 89
all 20357
imp 20358 89
+ 1099 5
= 20360 20347
imp 20361 89
all 20362
imp 20363 89
imp 20364 89
imp 20346 20365
imp 20366 89
imp 20359 20367
imp 20354 20368
all 20369
= 184 18574
imp 20371 89
all 20372
imp 20373 89
+ 18579 17
= 1916 20375
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
imp 20374 20380
imp 20381 89
* 18574 1
= 20383 5
imp 20384 89
all 20385
imp 20386 89
+ 1916 5
= 20388 20375
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
imp 20374 20393
imp 20394 89
imp 20387 20395
imp 20382 20396
all 20397
all 20398
= 2076 845
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 843 20404
imp 20405 89
+ 2076 5
= 20407 845
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
imp 843 20412
imp 20413 89
imp 857 20414
imp 20406 20415
all 20416
all 20417
all 20418
spec 871 591 2679
spec 20419 755 20420
spec 20399 5 20421
spec 20370 1 20422
spec 20340 20342 20423
mp 910 20424 2679
= 19445 20145
imp 20426 89
all 20427
imp 20428 89
* 1165 901
s 20430
* 20431 142
s 20432
= 20326 20433
imp 20434 89
all 20435
imp 20436 89
* 20433 5
= 20326 20438
imp 20439 89
all 20440
imp 20441 89
imp 20437 20442
= 20355 17
imp 20444 89
all 20445
imp 20446 89
= 20355 69
imp 20448 89
all 20449
imp 20450 89
imp 20447 20451
all 20452
spec 671 20079 2679
spec 20453 20082 20454
spec 20443 20341 20455
* 6 901
s 20457
* 20458 1
= 20459 20433
imp 20460 89
all 20461
imp 20462 89
imp 8575 20463
spec 20464 5 2679
mp 894 20465 2679
mp 20429 20456 20466
mp 20325 20425 20467
intro 20468
intro 20469
gen 20470
gen 20471
mp 20160 20321 20472
intro 20473
mp 20163 20169 20474
intro 20475
mp 20131 2679 20476
intro 20477
gen 20478
mp 20090 20113 20479
intro 20480
dne 20481
intro 20482
intro 20483
intro 20484
gen 20485
gen 20486
gen 20487
gen 20488
mp 934 20078 20489
intro 20490
mp 843 2679 2679
intro 20492
intro 20493
mp 851 2679 20494
intro 20495
dne 20496
mp 843 2679 20497
mp 849 2679 2679
intro 20499
intro 20500
mp 851 2679 20501
intro 20502
dne 20503
+ 591 17
= 20505 20114
imp 20506 89
all 20507
imp 20508 89
= 19367 17
imp 20510 89
all 20511
+ 18828 142
= 7024 20513
imp 20514 89
all 20515
imp 20516 89
* 8 6397
+ 20518 127
= 20505 20519
spec 20515 8 2679
* 18 18823
+ 20522 142
= 5694 20523
* 5 6397
+ 20525 127
subst 3281 591 20526 2679 3565
* 17 18823
+ 20528 142
+ 20529 1
= 20530 20523
* 18823 5
= 1 20532
refl 19367
law 20534
subst 20533 19367 17 2679 20535
subst 1472 17 19367 20536 8118
+ 20529 20532
= 20538 1
* 1 3047
* 5 3047
* 5 755
+ 20542 127
+ 20541 20543
+ 5 20544
+ 3715 20545
+ 20540 20546
+ 1 20547
= 1 20523
= 20523 1
+ 20541 20542
+ 5 20551
+ 3715 20552
+ 20540 20553
+ 1 20554
+ 20555 127
* 5 3603
* 17 3603
+ 20558 14176
+ 17 20559
+ 14299 20560
+ 20557 20561
+ 5 20562
+ 20563 142
= 20564 1
+ 20554 127
+ 1 20566
+ 20562 142
+ 5 20568
= 20569 8
= 20568 1
+ 20553 127
+ 20540 20572
+ 20561 142
+ 20557 20574
+ 20557 1
= 20575 20576
= 20574 1
+ 20552 127
+ 3715 20579
+ 20560 142
+ 14299 20581
+ 14299 1
= 20582 20583
= 20581 1
+ 20551 127
+ 5 20586
+ 20559 142
+ 17 20588
= 20589 25
+ 20559 1
+ 14176 1
+ 20558 20592
= 20591 20593
* 127 3669
+ 20595 5
+ 20596 1
+ 20595 8
= 20597 20598
all 20599
spec 23 20541 2679
spec 20600 20542 20601
spec 20594 127 20602
refl 20587
law 20604
subst 20590 20586 20544 20603 20605
+ 20560 1
+ 17 20591
= 20607 20608
= 174 8256
all 20610
spec 23 5 2679
spec 20611 20551 20612
spec 20609 127 20613
subst 20585 20587 20545 20606 20614
refl 20580
law 20616
subst 20584 20579 20545 20615 20617
+ 20561 1
+ 14299 20607
= 20619 20620
+ 14301 5
+ 20622 1
+ 14301 8
= 20623 20624
all 20625
spec 23 3715 2679
spec 20626 20552 20627
spec 20621 127 20628
subst 20578 20580 20546 20618 20629
refl 20573
law 20631
subst 20577 20572 20546 20630 20632
+ 20562 1
+ 20557 20619
= 20634 20635
* 17 3669
+ 20637 5
+ 20638 1
+ 20637 8
= 20639 20640
all 20641
spec 23 20540 2679
spec 20642 20553 20643
spec 20636 127 20644
subst 20571 20573 20547 20633 20645
refl 20567
law 20647
subst 20570 20566 20547 20646 20648
+ 20563 1
+ 5 20634
= 20650 20651
spec 22 20554 7617
spec 20652 127 20653
subst 20565 20567 20548 20649 20654
= 20523 7573
= 20522 1
+ 3047 755
+ 51 20658
* 13 20659
+ 3603 591
+ 51 20661
* 5915 20662
= 20663 1
+ 20540 3715
+ 1 20665
+ 20666 20552
+ 20557 14299
+ 5 20668
+ 20669 20560
= 20670 1
+ 20665 20552
+ 1 20672
+ 20668 20560
+ 5 20674
= 20675 8
+ 20668 1
+ 20557 20583
= 20677 20678
spec 20642 3715 20643
spec 20679 20552 20680
refl 20673
law 20682
subst 20676 20672 20554 20681 20683
+ 20669 1
+ 5 20677
= 20685 20686
spec 22 20665 7617
spec 20687 20552 20688
subst 20671 20673 20555 20684 20689
* 1 20659
* 5 20659
+ 20691 20692
* 5 20662
* 17 20662
+ 20694 20695
= 20696 1
+ 20666 20692
+ 20669 20695
= 20699 20685
= 20695 1
* 5 20658
+ 8289 20702
* 17 20661
+ 11739 20704
= 20705 1
+ 5 20702
+ 17 20704
= 20708 25
+ 3603 1
* 17 20710
+ 20558 70
= 20711 20712
* 127 8
+ 163 330
= 20714 20715
all 20716
spec 74 5 2679
spec 20717 3047 20718
spec 20713 755 20719
refl 20707
law 20721
subst 20709 20702 20551 20720 20722
+ 1 20704
= 20705 20724
spec 53 5 2679
refl 20703
law 20727
subst 20725 8289 5 20726 20728
subst 20706 20707 20552 20723 20729
* 17 298
+ 11739 70
= 20731 20732
spec 20717 51 20718
spec 20733 20658 20734
subst 20701 20703 20552 20730 20735
refl 20698
law 20737
subst 20700 20692 20552 20736 20738
+ 1 20695
= 20696 20740
= 20694 1
* 1 20658
+ 52 20743
* 5 20661
+ 8289 20745
= 20746 1
+ 1 20743
+ 5 20745
= 20749 8
* 5 20710
+ 20557 59
= 20751 20752
spec 73 3047 8299
spec 20753 755 20754
refl 20748
law 20756
subst 20750 20743 20665 20755 20757
+ 1 20745
= 20746 20759
refl 20744
law 20761
subst 20760 52 1 8292 20762
subst 20747 20748 20666 20758 20763
spec 8298 20658 8300
subst 20742 20744 20666 20764 20765
refl 20693
law 20767
subst 20741 20691 20666 20766 20768
subst 20697 20698 20667 20739 20769
* 5915 1
+ 59 70
= 20771 20772
spec 80 1 2679
spec 79 5 20774
spec 20773 20659 20775
subst 20664 20693 20667 20770 20776
subst 20664 20667 20555 20690 20777
* 13 6397
* 5915 18823
= 20780 20771
= 18823 1
+ 20658 51
+ 20661 51
= 20784 1
+ 51 755
+ 3047 20786
+ 3603 298
+ 51 20710
= 20788 20789
+ 3669 8
+ 3669 1
+ 5 20792
= 20791 20793
all 20794
spec 34 3047 2679
spec 20795 51 20796
spec 20790 755 20797
+ 3047 7321
+ 591 51
+ 3603 20800
= 20801 20710
spec 14645 51 14646
refl 20799
law 20804
subst 20802 7321 20786 20803 20805
+ 20661 1
+ 3603 7272
= 20807 20808
+ 3669 5
+ 20810 1
= 20811 20791
all 20812
spec 23 3047 2679
spec 20813 755 20814
spec 20809 51 20815
subst 20785 20799 20787 20806 20816
subst 20785 20787 20659 20798 20817
s 20658
= 1 20784
+ 20658 0
s 20821
+ 20661 0
s 20823
= 20824 208
add0 20658
law 20826
refl 20822
law 20828
subst 20825 20821 20658 20827 20829
addS 20658 0
law 20831
subst 20785 20822 20819 20830 20832
refl 20783
law 20834
subst 20820 20783 20819 20833 20835
= 18823 208
= 18822 1
* 7307 755
* 20786 591
= 20840 1
+ 755 3047
spec 14645 3047 14646
+ 20203 3047
* 51 591
+ 20845 3603
+ 1 3603
= 20846 20847
spec 56 755 2679
refl 20844
law 20850
subst 20848 20203 755 20849 20851
* 20786 1
+ 55 1559
= 20853 20854
spec 5712 142 5713
spec 20855 755 20856
subst 20841 20844 20842 20852 20857
subst 20841 20842 20658 20843 20858
= 18822 3637
= 940 1
= 1 7321
= 7321 1
+ 142 0
s 20864
= 6776 208
add0 142
law 20867
refl 20865
law 20869
subst 20866 20864 142 20868 20870
addS 142 0
law 20872
subst 20863 20865 434 20871 20873
refl 7319
law 20875
subst 20862 7319 434 20874 20876
subst 20861 7319 7307 7324 20877
refl 6396
law 20879
subst 20860 434 7307 20878 20880
subst 20838 20839 20658 20859 20881
refl 6397
law 20883
subst 20837 6396 20658 20882 20884
subst 20782 20819 20783 20836 20885
subst 20782 20783 20659 20818 20886
refl 20779
law 20888
subst 20781 6397 20659 20887 20889
= 20522 18828
refl 20518
law 20892
subst 20891 8 13 8396 20893
subst 20657 20779 20660 20890 20894
subst 20657 20660 20555 20778 20895
refl 20519
law 20897
subst 20656 20518 20555 20896 20898
subst 20550 20556 20548 20655 20899
subst 20549 20519 20548 20900 20898
+ 20545 20666
+ 14176 142
+ 20558 20903
+ 17 20904
+ 20905 20669
= 20906 1
+ 3715 20544
+ 20540 20908
+ 1 20909
+ 5 20910
+ 14299 20904
+ 20557 20912
+ 5 20913
+ 17 20914
= 20915 1
+ 5 20909
+ 1 20917
+ 17 20913
+ 5 20919
= 20920 8
= 20919 1
+ 5 20908
+ 20540 20923
+ 17 20912
+ 20557 20925
= 20926 20576
+ 17 20583
+ 14299 25
= 20928 20929
spec 8259 3715 8260
spec 20930 20544 20931
refl 20924
law 20933
subst 20927 20923 20546 20932 20934
+ 17 20576
+ 20557 25
= 20936 20937
spec 8259 20540 8260
spec 20938 20908 20939
subst 20922 20924 20547 20935 20940
refl 20918
law 20942
subst 20921 20917 20547 20941 20943
spec 32 20909 8261
subst 20916 20918 20548 20944 20945
+ 20544 20666
+ 5 20947
+ 20904 20669
+ 17 20949
= 20950 25
= 20949 1
+ 3715 20543
+ 20540 20953
+ 1 20954
+ 20541 20955
+ 14299 20903
+ 20557 20957
+ 5 20958
+ 20558 20959
= 20960 1
+ 20541 20954
+ 1 20962
+ 20558 20958
+ 5 20964
= 20965 8
= 20964 1
+ 20541 20953
+ 20540 20968
+ 20558 20957
+ 20557 20970
= 20971 20576
+ 20558 20583
+ 20558 1
+ 14299 20974
= 20973 20975
+ 20595 1
+ 5 20977
= 20598 20978
all 20979
spec 34 20541 2679
spec 20980 3715 20981
spec 20976 20543 20982
refl 20969
law 20984
subst 20972 20968 20908 20983 20985
+ 20558 20576
+ 20557 20974
= 20987 20988
spec 20980 20540 20981
spec 20989 20953 20990
subst 20967 20969 20909 20986 20991
refl 20963
law 20993
subst 20966 20962 20909 20992 20994
+ 20558 8
+ 5 20974
= 20996 20997
spec 20980 1 20981
spec 20998 20954 20999
subst 20961 20963 20910 20995 21000
+ 20543 20666
+ 20541 21002
+ 20903 20669
+ 20558 21004
= 21005 20974
= 21004 1
+ 3715 127
+ 20540 21008
+ 1 21009
+ 20542 21010
+ 14299 142
+ 20557 21012
+ 5 21013
+ 14176 21014
= 21015 1
+ 20542 21009
+ 1 21017
+ 14176 21013
+ 5 21019
= 21020 8
= 21019 1
+ 20542 21008
+ 20540 21023
+ 14176 21012
+ 20557 21025
= 21026 20576
+ 14176 20583
+ 14299 20592
= 21028 21029
+ 6226 8
+ 6226 1
+ 5 21032
= 21031 21033
all 21034
spec 34 20542 2679
spec 21035 3715 21036
spec 21030 127 21037
refl 21024
law 21039
subst 21027 21023 20953 21038 21040
+ 14176 20576
+ 20557 20592
= 21042 21043
spec 21035 20540 21036
spec 21044 21008 21045
subst 21022 21024 20954 21041 21046
refl 21018
law 21048
subst 21021 21017 20954 21047 21049
+ 14176 8
+ 5 20592
= 21051 21052
spec 21035 1 21036
spec 21053 21009 21054
subst 21016 21018 20955 21050 21055
+ 127 20666
+ 20542 21057
+ 142 20669
+ 14176 21059
= 21060 20592
= 21059 1
+ 127 20665
+ 1 21063
+ 142 20668
+ 5 21065
= 21066 8
= 21065 1
+ 127 3715
+ 20540 21069
+ 142 14299
+ 20557 21071
= 21072 20576
spec 7574 3715 7575
refl 21070
law 21075
subst 21073 21069 21008 21074 21076
+ 142 20576
+ 20557 143
= 21078 21079
spec 7586 20540 7587
spec 21080 3715 21081
subst 21068 21070 21009 21077 21082
refl 21064
law 21084
subst 21067 21063 21009 21083 21085
spec 7586 1 7587
spec 7314 20665 21087
subst 21062 21064 21010 21086 21088
refl 21058
law 21090
subst 21061 21057 21010 21089 21091
+ 20903 1
+ 14176 143
= 21093 21094
+ 6226 5
+ 21096 1
= 21097 21031
all 21098
spec 23 20542 2679
spec 21099 127 21100
spec 21095 20666 21101
subst 21007 21058 21011 21092 21102
subst 21007 21011 20955 21056 21103
refl 21003
law 21105
subst 21006 21002 20955 21104 21106
+ 20904 1
+ 20558 21093
= 21108 21109
spec 20600 20543 20601
spec 21110 20666 21111
subst 20952 21003 20956 21107 21112
subst 20952 20956 20910 21001 21113
refl 20948
law 21115
subst 20951 20947 20910 21114 21116
+ 20905 1
+ 17 21108
= 21118 21119
spec 20611 20544 20612
spec 21120 20666 21121
subst 20907 20948 20911 21117 21122
subst 20907 20911 20548 20946 21123
+ 20545 19367
+ 20905 20532
= 21126 21118
= 20532 1
* 20659 1
* 20662 5
= 21130 1
* 20658 1
+ 55 21132
* 20661 5
+ 557 21134
= 21135 1
+ 1 21132
+ 5 21134
= 21138 8
= 21134 1
+ 4469 1559
* 3603 5
+ 21142 3626
= 21143 1
+ 20540 1559
+ 20557 3626
= 21146 20576
refl 21145
law 21148
subst 21147 1559 3715 4506 21149
= 21143 15291
= 21142 1
* 142 3715
* 755 14299
= 21154 1
* 4496 755
* 20542 1
* 5 1559
= 21157 21158
spec 85 142 12290
spec 21159 755 21160
* 1592 755
* 1557 591
= 21163 3637
spec 4456 1 4457
refl 21162
law 21166
subst 21164 1592 4496 21165 21167
= 1 21163
spec 3630 1 3631
spec 4433 755 21170
subst 21169 21162 21153 21171 21167
subst 21155 21162 21156 21168 21172
subst 21155 21156 20540 21161 21173
* 755 3626
= 21175 1559
refl 4470
law 21177
subst 21176 1559 3715 4506 21178
spec 3678 1 3679
subst 21152 4470 21153 21179 21180
subst 21152 21153 20540 21174 21181
refl 21141
law 21183
subst 21151 4469 20540 21182 21184
subst 21144 21145 20665 21150 21185
* 20661 1
+ 3676 2882
= 21187 21188
* 20810 1
+ 3708 59
= 21190 21191
all 21192
spec 80 3047 2679
spec 21193 755 21194
spec 21189 1 21195
subst 21140 21141 20665 21186 21196
refl 21137
law 21198
subst 21139 21132 20665 21197 21199
+ 1 21134
= 21135 21201
spec 56 1 2679
refl 21133
law 21204
subst 21202 55 1 21203 21205
subst 21136 21137 20666 21200 21206
* 20662 1
+ 55 21187
= 21208 21209
spec 5712 20658 5713
spec 21210 1 21211
subst 21131 21133 20666 21207 21212
= 20532 64
subst 21214 6397 20659 20887 20535
subst 21128 21129 20666 21213 21215
refl 21125
law 21217
subst 21127 19367 20666 21216 21218
+ 1 20532
= 20538 21220
= 20529 1
= 20529 7573
= 20528 1
= 20528 70
refl 20525
law 21226
subst 21225 6397 20659 20887 21227
subst 21224 20692 20552 20736 21228
refl 20526
law 21230
subst 21223 20525 20552 21229 21231
subst 21222 20579 20545 20615 21232
+ 20526 19367
refl 21234
law 21235
subst 21221 20526 20545 21233 21236
subst 20539 21125 20902 21219 21237
subst 20539 20902 20548 21124 21238
subst 20539 20548 20519 20901 21239
subst 20531 19367 17 20537 21240
subst 20524 20526 591 20527 21241
mp 20520 20521 21242
intro 21243
mp 20517 2679 21244
intro 21245
gen 21246
mp 20512 2679 21247
intro 21248
dne 21249
mp 20509 2679 21250
intro 21251
gen 21252
mp 848 20504 21253
intro 21254
dne 21255
mp 862 20498 21256
intro 21257
intro 21258
intro 21259
gen 21260
gen 21261
gen 21262
gen 21263
gen 21264
mp 872 20491 21265
intro 21266
* 1042 1687
+ 127 21268
= 21269 1
* 1 6425
* 127 127
* 17 21272
* 1 21273
+ 17 1823
+ 5 21275
+ 21274 21276
+ 12273 21277
+ 21271 21278
+ 64 21279
* 5 1687
+ 21281 127
* 21282 434
+ 21283 17
= 1 21284
= 21284 1
+ 21274 21275
+ 12273 21287
+ 21271 21288
+ 64 21289
+ 21290 5
* 5 1818
* 142 142
* 127 21293
* 5 21294
+ 127 2462
+ 21295 21296
+ 12186 21297
+ 21292 21298
+ 3103 21299
+ 21300 17
= 21301 1
+ 21289 5
+ 64 21303
+ 21299 17
+ 3103 21305
= 21306 8370
= 21305 1
+ 21288 5
+ 21271 21309
+ 21298 17
+ 21292 21311
+ 21292 1
= 21312 21313
= 21311 1
+ 21287 5
+ 12273 21316
+ 21297 17
+ 12186 21318
+ 12186 1
= 21319 21320
= 21318 1
+ 21275 5
+ 21274 21323
+ 21296 17
+ 21295 21325
+ 21295 1
= 21326 21327
= 21325 1
+ 5 1823
+ 17 21330
+ 127 25
+ 17 128
= 21332 21333
spec 7315 5 7316
spec 21334 1823 21335
+ 17 8411
+ 2462 17
+ 127 21338
= 21339 128
+ 2462 1
+ 1 2462
= 21341 21342
spec 15 1823 2679
spec 21343 5 21344
refl 21337
law 21346
subst 21340 8411 21330 21345 21347
+ 21296 1
+ 127 21341
= 21349 21350
spec 7334 1823 7335
spec 21351 5 21352
subst 21329 21337 21331 21348 21353
subst 21329 21331 21276 21336 21354
refl 21324
law 21356
subst 21328 21323 21276 21355 21357
+ 21297 1
+ 21295 21349
= 21359 21360
* 755 755
* 142 21362
* 17 21363
+ 21364 5
+ 21365 1
+ 21364 8
= 21366 21367
all 21368
spec 23 21274 2679
spec 21369 21275 21370
spec 21361 5 21371
subst 21322 21324 21277 21358 21372
refl 21317
law 21374
subst 21321 21316 21277 21373 21375
+ 21298 1
+ 12186 21359
= 21377 21378
* 17 3047
+ 21380 5
+ 21381 1
+ 21380 8
= 21382 21383
all 21384
spec 23 12273 2679
spec 21385 21287 21386
spec 21379 5 21387
subst 21315 21317 21278 21376 21388
refl 21310
law 21390
subst 21314 21309 21278 21389 21391
+ 21299 1
+ 21292 21377
= 21393 21394
* 17 2465
+ 21396 5
+ 21397 1
+ 21396 8
= 21398 21399
all 21400
spec 23 21271 2679
spec 21401 21288 21402
spec 21395 5 21403
subst 21308 21310 21279 21392 21404
refl 21304
law 21406
subst 21307 21303 21279 21405 21407
+ 21300 1
+ 3103 21393
= 21409 21410
spec 8414 21289 8415
spec 21411 5 21412
subst 21302 21304 21280 21408 21413
= 21284 42
= 21283 1
+ 12273 17
+ 64 21417
* 21418 7254
+ 12186 127
+ 3103 21420
* 21421 7307
= 21422 1
+ 64 21271
+ 21424 21288
+ 3103 21292
+ 21426 1
+ 3103 21313
= 21427 21428
spec 8414 21271 8415
spec 21429 21288 21430
* 64 7254
* 21417 7254
+ 21432 21433
* 3103 7307
* 21420 7307
+ 21435 21436
= 21437 1
+ 21424 21433
+ 21426 21436
= 21440 21427
= 21436 1
+ 12273 21274
+ 21443 21275
+ 12186 21295
+ 21445 1
+ 12186 21327
= 21446 21447
spec 21385 21274 21386
spec 21448 21275 21449
* 12273 7254
* 17 7254
+ 21451 21452
* 12186 7307
* 127 7307
+ 21454 21455
= 21456 1
+ 21443 21452
+ 21445 21455
= 21459 21446
= 21455 1
+ 11739 1823
* 127 51
+ 21463 2462
= 21464 21342
refl 21462
law 21466
subst 21465 11739 17 11740 21467
* 127 298
+ 21463 330
= 21469 21470
= 7820 7825
all 21472
spec 74 17 2679
spec 21473 51 21474
spec 21471 127 21475
subst 21461 21462 21275 21468 21476
refl 21458
law 21478
subst 21460 21452 21275 21477 21479
+ 1 21455
= 21456 21481
= 21454 1
* 12273 51
* 12273 127
+ 21484 21485
* 12186 51
* 12186 142
+ 21487 21488
= 21489 1
+ 12273 21485
+ 12186 21488
= 21492 21320
= 21488 1
* 1823 127
* 1 21495
* 2462 142
* 5 21497
= 21498 59
spec 12342 127 12343
refl 21496
law 21501
subst 21499 21495 21273 21500 21502
* 12186 1
* 5 12340
= 21504 21505
spec 85 1823 12290
spec 21506 127 21507
subst 21494 21496 21274 21503 21508
refl 21491
law 21510
subst 21493 21485 21274 21509 21511
+ 1 21488
= 21489 21513
spec 53 12273 2679
refl 21486
law 21516
subst 21514 21484 12273 21515 21517
subst 21490 21491 21443 21512 21518
* 12186 298
+ 21487 21504
= 21520 21521
* 21380 8
* 21380 5
* 21380 1
+ 21524 21525
= 21523 21526
all 21527
spec 74 12273 2679
spec 21528 51 21529
spec 21522 127 21530
subst 21483 21486 21443 21519 21531
refl 21453
law 21533
subst 21482 21451 21443 21532 21534
subst 21457 21458 21444 21480 21535
* 21420 1
+ 21504 330
= 21537 21538
* 21381 1
+ 21525 59
= 21540 21541
all 21542
spec 80 12273 2679
spec 21543 17 21544
spec 21539 7254 21545
subst 21442 21453 21444 21536 21546
subst 21442 21444 21288 21450 21547
refl 21439
law 21549
subst 21441 21433 21288 21548 21550
+ 1 21436
= 21437 21552
= 21435 1
* 64 51
* 64 127
+ 21555 21556
* 3103 51
* 3103 142
+ 21558 21559
= 21560 1
+ 64 21556
+ 3103 21559
= 21563 8370
* 3103 1
* 5 70
= 21565 21566
spec 85 5 12290
spec 21567 127 21568
refl 21562
law 21570
subst 21564 21556 21271 21569 21571
+ 1 21559
= 21560 21573
spec 53 64 2679
refl 21557
law 21576
subst 21574 21555 64 21575 21577
subst 21561 21562 21424 21572 21578
* 3103 298
+ 21558 21565
= 21580 21581
* 1823 8
* 1823 5
+ 21584 12312
= 21583 21585
all 21586
spec 74 64 2679
spec 21587 51 21588
spec 21582 127 21589
subst 21554 21557 21424 21579 21590
refl 21434
law 21592
subst 21553 21432 21424 21591 21593
subst 21438 21439 21425 21551 21594
* 21421 1
+ 21565 21537
= 21596 21597
* 8411 1
+ 12312 59
= 21599 21600
all 21601
spec 80 64 2679
spec 21602 21417 21603
spec 21598 7254 21604
subst 21423 21434 21425 21595 21605
subst 21423 21425 21290 21431 21606
* 21418 394
* 21421 434
= 21609 21596
= 434 1
= 1 7319
= 7319 1
= 20865 208
refl 7286
law 21615
subst 21614 6916 127 12892 21616
addS 127 0
law 21618
subst 21613 7286 394 21617 21619
refl 7283
law 21621
subst 21612 7283 394 21620 21622
subst 21611 7283 7254 7611 21623
refl 21608
law 21625
subst 21610 394 7254 21624 21626
* 1 434
= 21283 21628
= 21282 1
+ 64 12273
+ 21631 17
+ 3103 12186
+ 21633 1
+ 3103 21320
= 21634 21635
spec 8414 12273 8415
spec 21636 17 21637
= 21282 5694
= 21281 1
* 1 21330
* 5 25
+ 3103 59
= 21642 21643
spec 73 5 8299
spec 21644 1823 21645
= 21281 59
= 1687 1
= 1687 42
refl 828
law 21650
subst 21649 739 1823 12282 21651
subst 21648 8411 21330 21345 21652
refl 831
law 21654
subst 21647 828 21330 21653 21655
subst 21640 21641 21631 21646 21656
refl 832
law 21658
subst 21639 831 21631 21657 21659
subst 21630 21632 21418 21638 21660
refl 833
law 21662
subst 21629 832 21418 21661 21663
subst 21416 21608 21419 21627 21664
subst 21416 21419 21290 21607 21665
refl 834
law 21667
subst 21415 833 21290 21666 21668
subst 21286 21291 21280 21414 21669
subst 21285 834 21280 21670 21668
+ 21274 21330
+ 12273 21672
+ 21271 21673
+ 64 21674
+ 17 21675
+ 17 2462
+ 21295 21677
+ 12186 21678
+ 21292 21679
+ 3103 21680
+ 127 21681
= 21682 1
+ 17 21674
+ 64 21684
+ 127 21680
+ 3103 21686
= 21687 8370
= 21686 1
+ 17 21673
+ 21271 21690
+ 127 21679
+ 21292 21692
= 21693 21313
= 21692 1
+ 17 21672
+ 12273 21696
+ 127 21678
+ 12186 21698
= 21699 21320
= 21698 1
+ 21274 21331
+ 127 21677
+ 21295 21703
= 21704 21327
refl 21702
law 21706
subst 21705 21331 21276 21336 21707
+ 127 21327
+ 21295 128
= 21709 21710
spec 7315 21274 7316
spec 21711 21330 21712
subst 21701 21702 21277 21708 21713
refl 21697
law 21715
subst 21700 21696 21277 21714 21716
+ 127 21320
+ 12186 128
= 21718 21719
spec 7315 12273 7316
spec 21720 21672 21721
subst 21695 21697 21278 21717 21722
refl 21691
law 21724
subst 21694 21690 21278 21723 21725
+ 127 21313
+ 21292 128
= 21727 21728
spec 7315 21271 7316
spec 21729 21673 21730
subst 21689 21691 21279 21726 21731
refl 21685
law 21733
subst 21688 21684 21279 21732 21734
+ 127 8370
+ 3103 128
= 21736 21737
spec 7315 64 7316
spec 21738 21674 21739
subst 21683 21685 21280 21735 21740
= 21269 128
= 21268 1
+ 1 5676
+ 51 21744
* 21745 21330
+ 5 11918
+ 51 21747
* 21748 21677
= 21749 1
+ 21271 21443
+ 64 21751
+ 21330 21752
+ 21292 21445
+ 3103 21754
+ 21677 21755
= 21756 1
+ 21274 1823
+ 12273 21758
+ 21271 21759
+ 64 21760
+ 5 21761
+ 21295 2462
+ 12186 21763
+ 21292 21764
+ 3103 21765
+ 17 21766
= 21767 1
+ 5 21760
+ 64 21769
+ 17 21765
+ 3103 21771
= 21772 8370
= 21771 1
+ 5 21759
+ 21271 21775
+ 17 21764
+ 21292 21777
= 21778 21313
= 21777 1
+ 5 21758
+ 12273 21781
+ 17 21763
+ 12186 21783
= 21784 21320
+ 17 21327
+ 21295 25
= 21786 21787
spec 8259 21274 8260
spec 21788 1823 21789
refl 21782
law 21791
subst 21785 21781 21672 21790 21792
+ 17 21320
+ 12186 25
= 21794 21795
spec 8259 12273 8260
spec 21796 21758 21797
subst 21780 21782 21673 21793 21798
refl 21776
law 21800
subst 21779 21775 21673 21799 21801
+ 17 21313
+ 21292 25
= 21803 21804
spec 8259 21271 8260
spec 21805 21759 21806
subst 21774 21776 21674 21802 21807
refl 21770
law 21809
subst 21773 21769 21674 21808 21810
+ 17 8370
= 21812 8409
spec 8259 64 8260
spec 21813 21760 21814
subst 21768 21770 21675 21811 21815
+ 1823 21752
+ 5 21817
+ 2462 21755
+ 17 21819
= 21820 25
= 21819 1
+ 1823 21751
+ 64 21823
+ 2462 21754
+ 3103 21825
= 21826 8370
= 21825 1
+ 1823 21443
+ 21271 21829
+ 2462 21445
+ 21292 21831
= 21832 21313
= 21831 1
+ 1823 21274
+ 12273 21835
+ 2462 21295
+ 12186 21837
= 21838 21320
spec 21343 21274 21344
refl 21836
law 21841
subst 21839 21835 21758 21840 21842
+ 2462 21320
+ 12186 21341
= 21844 21845
+ 3047 8
+ 3047 1
+ 5 21848
= 21847 21849
all 21850
spec 34 1823 2679
spec 21851 12273 21852
spec 21846 21274 21853
subst 21834 21836 21759 21843 21854
refl 21830
law 21856
subst 21833 21829 21759 21855 21857
+ 2462 21313
+ 21292 21341
= 21859 21860
spec 21851 21271 21852
spec 21861 21443 21862
subst 21828 21830 21760 21858 21863
refl 21824
law 21865
subst 21827 21823 21760 21864 21866
+ 2462 8370
+ 3103 21341
= 21868 21869
spec 21851 64 21852
spec 21870 21751 21871
subst 21822 21824 21761 21867 21872
refl 21818
law 21874
subst 21821 21817 21761 21873 21875
+ 21677 1
+ 17 21341
= 21877 21878
spec 20611 1823 20612
spec 21879 21752 21880
subst 21757 21818 21762 21876 21881
subst 21757 21762 21675 21816 21882
* 51 21330
* 21744 21330
+ 21884 21885
* 51 21677
* 21747 21677
+ 21887 21888
= 21889 1
+ 21330 21885
+ 21677 21888
= 21892 21877
= 21888 1
+ 21271 21274
+ 21631 21895
+ 21292 21295
+ 21633 21897
= 21898 1
+ 12273 21895
+ 64 21900
+ 12186 21897
+ 3103 21902
= 21903 8370
+ 12186 21313
+ 21292 21320
= 21905 21906
+ 21380 1
+ 5 21908
= 21383 21909
all 21910
spec 34 12273 2679
spec 21911 21271 21912
spec 21907 21274 21913
refl 21901
law 21915
subst 21904 21900 21751 21914 21916
spec 21636 21895 21637
subst 21899 21901 21752 21917 21918
* 5676 21330
+ 21641 21920
* 5 21677
* 11918 21677
+ 21922 21923
= 21924 1
+ 21631 21920
+ 21633 21923
= 21927 21634
= 21923 1
* 5676 5
* 5676 1823
+ 21930 21931
* 11918 17
* 11918 2462
+ 21933 21934
= 21935 1
+ 21271 21931
+ 21292 21934
= 21938 21313
= 21934 1
* 127 1823
* 1 21941
* 142 2462
* 5 21943
= 21944 59
= 21943 1
* 739 127
* 1686 142
= 21948 4496
refl 21947
law 21950
subst 21949 739 1823 12282 21951
= 1 21948
* 142 330
= 12260 21954
spec 4434 17 4435
spec 21955 127 21956
subst 21953 21947 21941 21957 21951
subst 21946 21947 21495 21952 21958
subst 21946 21495 21273 21500 21959
refl 21942
law 21961
subst 21945 21941 21273 21960 21962
spec 12289 1823 12291
subst 21940 21942 21274 21963 21964
refl 21937
law 21966
subst 21939 21931 21274 21965 21967
+ 1 21934
= 21935 21969
= 21933 1
* 1 163
* 5 161
= 21973 59
refl 21972
law 21975
subst 21974 163 6425 9373 21976
spec 12289 5 12291
subst 21971 21972 21271 21977 21978
refl 21932
law 21980
subst 21970 21930 21271 21979 21981
subst 21936 21937 21895 21968 21982
* 11918 25
+ 21933 12287
= 21984 21985
* 1813 8
* 1813 5
* 1813 1
+ 21988 21989
= 21987 21990
all 21991
spec 74 5676 2679
spec 21992 5 21993
spec 21986 1823 21994
subst 21929 21932 21895 21983 21995
refl 21926
law 21997
subst 21928 21920 21895 21996 21998
+ 1 21923
= 21924 22000
refl 21921
law 22002
subst 22001 21641 21631 21646 22003
subst 21925 21926 21896 21999 22004
* 21747 1
+ 59 12287
= 22006 22007
spec 79 5676 20774
spec 22008 21330 22009
subst 21894 21921 21896 22005 22010
subst 21894 21896 21752 21919 22011
refl 21891
law 22013
subst 21893 21885 21752 22012 22014
+ 1 21888
= 21889 22016
= 21887 1
* 51 1823
+ 557 22019
* 51 2462
+ 4876 22021
= 22022 1
+ 5 22019
+ 17 22021
= 22025 25
spec 56 1823 2679
refl 22024
law 22028
subst 22026 22019 1823 22027 22029
+ 1 22021
= 22022 22031
refl 22020
law 22033
subst 22032 557 5 6525 22034
subst 22023 22024 21330 22030 22035
* 51 25
+ 4876 55
= 22037 22038
spec 8331 5 8332
spec 22039 1823 22040
subst 22018 22020 21330 22036 22041
refl 21886
law 22043
subst 22017 21884 21330 22042 22044
subst 21890 21891 21753 22015 22045
* 21748 1
+ 55 22006
= 22047 22048
spec 5712 21744 5713
spec 22049 21330 22050
subst 21750 21886 21753 22046 22051
subst 21750 21753 21675 21883 22052
* 21745 828
* 21748 1687
= 22055 22047
refl 22054
law 22057
subst 22056 828 21330 21653 22058
* 1 1687
= 21268 22060
= 1042 1
+ 21744 51
+ 21747 51
= 22064 1
+ 51 5676
+ 1 22066
spec 7604 5676 7606
+ 5676 51
+ 1 22069
+ 11918 51
+ 5 22071
= 22072 8
+ 11918 1
+ 1 11918
= 22074 22075
spec 15 5676 2679
spec 22076 51 22077
refl 22070
law 22079
subst 22073 22069 22066 22078 22080
+ 21747 1
+ 5 22074
= 22082 22083
spec 22 5676 7617
spec 22084 51 22085
subst 22065 22070 22067 22081 22086
subst 22065 22067 21745 22068 22087
s 21744
= 1 22064
+ 21744 0
s 22091
+ 21747 0
s 22093
= 22094 208
add0 21744
law 22096
refl 22092
law 22098
subst 22095 22091 21744 22097 22099
addS 21744 0
law 22101
subst 22065 22092 22089 22100 22102
refl 22063
law 22104
subst 22090 22063 22089 22103 22105
= 1042 208
= 945 1
* 7254 1
* 7307 5
= 22110 1
+ 55 330
+ 557 1590
= 22113 1
+ 1 330
+ 5 1590
= 22116 8
refl 22115
law 22118
subst 22117 330 5676 12296 22119
+ 1 1590
= 22113 22121
refl 22112
law 22123
subst 22122 55 1 21203 22124
subst 22114 22115 21744 22120 22125
* 7307 1
+ 55 1592
= 22127 22128
spec 5712 127 5713
spec 22129 1 22130
subst 22111 22112 21744 22126 22131
= 945 64
refl 695
law 22134
subst 22133 394 7254 21624 22135
subst 22108 22109 21744 22132 22136
refl 827
law 22138
subst 22107 695 21744 22137 22139
subst 22062 22089 22063 22106 22140
subst 22062 22063 21745 22088 22141
refl 829
law 22143
subst 22061 827 21745 22142 22144
subst 21743 22054 21746 22059 22145
subst 21743 21746 21675 22053 22146
refl 830
law 22148
subst 21742 829 21675 22147 22149
subst 21270 21676 21280 21741 22150
subst 21270 21280 834 21671 22151
gen 22152
gen 22153
gen 22154
gen 22155
mp 839 21267 22156
intro 22157
imp 806 20086
all 22159
imp 22160 89
all 22161
imp 22162 89
imp 219 22163
all 22164
spec 22164 1 2679
spec 107 1 2679
mp 107 22166 22167
intro 22168
imp 694 20086
all 22170
imp 22171 89
all 22172
imp 22173 89
imp 317 22174
imp 22164 22175
all 22176
imp 2692 817
all 22178
imp 22179 89
all 22180
imp 22181 89
imp 112 22182
ind 22164
s 6429
* 22185 1
* 577 0
s 22187
= 22186 22188
imp 22189 89
all 22190
imp 22191 89
imp 2692 22192
all 22193
spec 22180 0 2679
mp 22194 22195 2720
intro 22196
intro 22197
mp 22183 22184 22198
spec 19327 5 19328
mp 117 22200 9863
mp 317 22201 2679
mp 219 2679 22202
* 18823 17
s 22204
= 20096 22205
imp 22206 89
all 22207
imp 22208 89
imp 12490 22209
all 22210
imp 22211 89
all 22212
imp 22213 89
= 6281 20290
imp 22215 89
all 22216
imp 22217 89
imp 22218 89
all 22219
* 896 5
= 22221 20301
imp 22222 89
all 22223
imp 22224 89
imp 22225 89
all 22226
imp 22227 89
imp 1654 22228
imp 20237 22229
imp 18821 22230
imp 12552 22231
imp 13396 1243
imp 302 22233
all 22234
* 1061 5
s 20326
= 22236 22237
imp 22238 89
all 22239
imp 22240 89
imp 22241 89
all 22242
imp 22243 89
imp 317 22244
imp 12477 22245
imp 22235 22246
imp 2899 22247
all 22248
imp 754 1137
imp 302 22250
all 22251
* 1094 5
* 18122 1
s 22254
= 22253 22255
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
imp 317 22262
imp 766 22263
imp 22252 22264
imp 12615 22265
all 22266
all 22267
spec 787 127 2679
spec 22268 17 22269
spec 22249 17 22270
spec 22232 5 22271
mp 750 22272 2679
mp 762 22273 2679
spec 107 17 2679
mp 12375 22274 22275
mp 1116 22276 2679
* 20431 17
s 22278
= 20459 22279
imp 22280 89
all 22281
imp 22282 89
imp 15537 22283
all 22284
imp 22285 89
all 22286
imp 22287 89
= 7 1165
imp 22289 89
all 22290
imp 22291 89
* 19080 1
* 19111 17
s 22294
= 22293 22295
imp 22296 89
all 22297
imp 22298 89
imp 22292 22299
all 22300
imp 22301 89
all 22302
imp 22303 89
* 142 22279
+ 22305 17
* 20431 22306
s 22307
= 20459 22308
imp 22309 89
all 22310
imp 22311 89
imp 15537 22312
all 22313
* 17 20290
+ 22315 1
spec 22302 22316 2679
* 1094 1
= 22318 5
imp 22319 89
all 22320
imp 22321 89
s 20532
* 20145 22323
* 127 22323
+ 22325 5
* 18823 22326
s 22327
= 1 22308
* 20431 1
s 22330
* 142 22331
+ 22332 1
* 20431 22333
s 22334
* 20433 22331
= 22335 22336
* 19111 1
s 22338
* 5 22339
+ 22340 1
* 19111 22341
s 22342
* 19111 5
s 22344
* 22345 22339
= 22343 22346
all 22347
spec 798 18823 2679
spec 22348 127 22349
spec 22337 5 22350
refl 22328
law 22352
subst 22329 22328 22324 22351 22353
imp 2502 89
* 20433 22279
= 20459 22356
imp 22357 89
all 22358
imp 22359 89
* 19111 755
s 22361
= 22318 22362
imp 22363 89
all 22364
imp 22365 89
* 22362 5
= 22318 22367
imp 22368 89
all 22369
imp 22370 89
imp 22366 22371
= 20383 17
imp 22373 89
all 22374
imp 22375 89
= 20383 69
imp 22377 89
all 22378
imp 22379 89
imp 22376 22380
all 22381
* 208 591
s 22383
spec 671 22384 2679
spec 22382 20145 22385
spec 22372 22323 22386
= 22293 22362
imp 22388 89
all 22389
imp 22390 89
imp 8575 22391
spec 22392 1 2679
spec 225 1 2679
spec 224 142 22394
spec 246 142 12491
mp 15537 22396 2679
mp 18268 22395 22397
mp 22355 22398 2679
mp 1695 22393 22399
mp 20463 22387 22400
mp 22360 2679 22401
intro 22402
* 19111 127
s 22404
* 22362 22405
= 22293 22406
imp 22407 89
all 22408
imp 22409 89
subst 261 1 142 2679 4728
* 1165 1066
s 22412
* 22413 1
= 22414 5
imp 22415 89
all 22416
imp 22417 89
* 22323 20145
= 1 22356
* 20433 1
* 1 20433
= 22421 22422
spec 66 20145 2679
spec 22423 22323 22424
refl 22324
law 22426
subst 22420 22324 22419 22425 22427
* 18092 1
= 22429 22279
imp 22430 89
all 22431
imp 22432 89
= 22414 22405
imp 22434 89
all 22435
imp 22436 89
* 22405 5
= 22414 22438
imp 22439 89
all 22440
imp 22441 89
imp 22437 22442
* 1379 1099
s 22444
* 22445 1
= 22446 17
imp 22447 89
all 22448
imp 22449 89
= 22446 69
imp 22451 89
all 22452
imp 22453 89
imp 22450 22454
all 22455
spec 671 18064 2679
spec 22456 22323 22457
spec 22443 20145 22458
* 18064 17
= 22460 22323
spec 22431 17 2679
mp 22461 22462 2679
intro 22463
mp 22433 22459 22464
subst 22418 22419 22324 22428 22465
subst 22410 142 1 22411 22466
mp 22360 2679 22467
intro 22468
mp 22355 22403 22469
intro 22470
dne 22471
subst 22322 22324 22328 22354 22472
intro 22473
gen 22474
mp 22314 22317 22475
intro 22476
mp 22304 2679 22477
intro 22478
gen 22479
mp 22217 2679 22480
intro 22481
dne 22482
mp 22288 2679 22483
intro 22484
gen 22485
mp 22220 22277 22486
intro 22487
dne 22488
mp 22214 2679 22489
intro 22490
gen 22491
mp 22162 22203 22492
intro 22493
dne 22494
intro 22495
intro 22496
gen 22497
mp 22177 22199 22498
mp 22165 22169 22499
intro 22500
intro 22501
gen 22502
gen 22503
mp 826 22158 22504
intro 22505
* 17 8962
+ 22507 5
* 127 22508
s 22509
= 22510 1
* 5 470
* 1 22512
+ 3724 3103
+ 22513 22514
+ 51 22515
s 739
* 22517 8962
= 1 22518
= 22518 1
+ 51 3103
* 22521 8964
+ 51 1823
* 22523 9391
= 22524 1
+ 22513 3103
+ 8964 22526
* 5 21273
+ 22528 1823
+ 9391 22529
= 22530 1
+ 3724 22526
+ 51 22532
+ 6425 22529
+ 51 22534
= 22535 298
+ 22528 1
+ 6425 22537
+ 22528 8969
= 22538 22539
+ 1818 8
= 22541 9403
all 22542
spec 34 3724 2679
spec 22543 22513 22544
spec 22540 3103 22545
refl 22533
law 22547
subst 22536 22532 22515 22546 22548
+ 9391 1
= 22550 9297
spec 8272 3724 8273
spec 22551 22526 22552
subst 22531 22533 22516 22549 22553
* 51 8964
* 3103 8964
+ 22555 22556
* 51 9391
* 1823 9391
+ 22558 22559
= 22560 1
+ 8964 22556
+ 9391 22559
= 22563 22550
= 22559 1
+ 3103 22513
= 5667 5701
spec 15 3103 2679
spec 22567 22513 22568
* 3103 3724
+ 21558 22570
* 1823 51
* 1823 6425
+ 22572 22573
= 22574 1
+ 3103 22570
+ 1823 22573
= 22577 5667
= 22573 1
* 1 470
* 5 22580
* 5 21272
* 17 22582
= 22583 1
* 64 470
spec 21567 470 21568
* 59 470
* 69 21272
* 1 21272
= 22588 22589
refl 22587
law 22591
subst 22590 59 64 3727 22592
= 1 22588
spec 12201 1 12202
spec 84 470 22595
subst 22594 22587 22581 22596 22592
subst 22584 22587 22585 22593 22597
subst 22584 22585 22513 22586 22598
* 17 3724
* 5 22600
* 127 6425
* 17 22602
= 22603 70
= 22602 1
* 3724 17
spec 12319 17 12320
* 70 17
* 163 127
= 22609 5676
refl 22608
law 22611
subst 22610 70 3724 8976 22612
= 1 22609
spec 12200 17 12330
subst 22614 22608 22600 22615 22612
subst 22605 22608 22606 22613 22616
subst 22605 22606 22580 22607 22617
refl 22601
law 22619
subst 22604 22600 22580 22618 22620
spec 14305 3724 14306
subst 22579 22601 22581 22621 22622
subst 22579 22581 22513 22599 22623
refl 22576
law 22625
subst 22578 22570 22513 22624 22626
+ 1 22573
= 22574 22628
spec 53 3103 2679
refl 22571
law 22631
subst 22629 21558 3103 22630 22632
subst 22575 22576 22566 22627 22633
* 1823 298
+ 22572 12312
= 22635 22636
* 2462 8
+ 12188 12340
= 22638 22639
all 22640
spec 74 3103 2679
spec 22641 51 22642
spec 22637 3724 22643
subst 22565 22571 22566 22634 22644
subst 22565 22566 22526 22569 22645
refl 22562
law 22647
subst 22564 22556 22526 22646 22648
+ 1 22559
= 22560 22650
= 22558 1
* 51 3724
+ 350 22653
* 51 6425
+ 350 22655
= 22656 1
+ 51 22653
+ 51 22655
= 22659 298
spec 56 3724 2679
refl 22658
law 22662
subst 22660 22653 3724 22661 22663
+ 1 22655
= 22656 22665
refl 22654
law 22667
subst 22666 350 51 8320 22668
subst 22657 22658 8964 22664 22669
spec 8327 3724 8333
subst 22652 22654 8964 22670 22671
refl 22557
law 22673
subst 22651 22555 8964 22672 22674
subst 22561 22562 22527 22649 22675
* 22523 1
+ 55 12312
= 22677 22678
spec 5712 3103 5713
spec 22679 8964 22680
subst 22525 22557 22527 22676 22681
subst 22525 22527 22516 22554 22682
* 22521 789
* 22523 8962
= 22685 22677
refl 22684
law 22687
subst 22686 789 8964 9007 22688
* 1 8962
= 22518 22690
= 22517 1
+ 3103 51
spec 22567 51 22568
s 3103
+ 1823 51
= 1 22696
= 22696 1
+ 3103 0
s 22699
+ 1823 0
s 22701
= 22702 208
add0 3103
law 22704
refl 22700
law 22706
subst 22703 22699 3103 22705 22707
addS 3103 0
law 22709
subst 22698 22700 22695 22708 22710
refl 22693
law 22712
subst 22697 22693 22695 22711 22713
= 22517 208
refl 794
law 22716
subst 22715 69 3103 11586 22717
subst 22692 22695 22693 22714 22718
subst 22692 22693 22521 22694 22719
refl 795
law 22721
subst 22691 794 22521 22720 22722
subst 22520 22684 22522 22689 22723
subst 22520 22522 22516 22683 22724
subst 22519 795 22516 22725 22722
+ 22515 51
+ 6425 1823
+ 22528 22728
+ 22729 51
= 22730 1
+ 51 22514
+ 22513 22732
+ 22528 298
+ 51 22537
= 22734 22735
* 17 21294
+ 22737 8
+ 22737 1
+ 5 22739
= 22738 22740
all 22741
spec 34 22513 2679
spec 22742 51 22743
spec 22736 22514 22744
+ 22514 51
+ 22513 22746
+ 22728 51
+ 22528 22748
= 22749 22537
= 22748 1
+ 3724 22521
= 9291 9297
spec 22543 51 22544
spec 22753 3103 22754
+ 3724 22693
+ 6425 22696
= 22757 8969
refl 22756
law 22759
subst 22758 22693 22521 22694 22760
+ 22728 1
+ 6425 5667
= 22762 22763
+ 9298 1
= 22765 22541
all 22766
spec 23 3724 2679
spec 22767 3103 22768
spec 22764 51 22769
subst 22751 22756 22752 22761 22770
subst 22751 22752 22732 22755 22771
refl 22747
law 22773
subst 22750 22746 22732 22772 22774
+ 22729 1
+ 22528 22762
= 22776 22777
+ 22737 5
+ 22779 1
= 22780 22738
all 22781
spec 23 22513 2679
spec 22782 22514 22783
spec 22778 51 22784
subst 22731 22747 22733 22775 22785
subst 22731 22733 22516 22745 22786
s 22515
= 1 22730
+ 22515 0
s 22790
+ 22729 0
s 22792
= 22793 208
add0 22515
law 22795
refl 22791
law 22797
subst 22794 22790 22515 22796 22798
addS 22515 0
law 22800
subst 22731 22791 22788 22799 22801
refl 22727
law 22803
subst 22789 22727 22788 22802 22804
= 22510 208
= 22509 1
* 1 3103
+ 22808 5
+ 1 22809
* 17 22810
* 5 1823
+ 22812 17
+ 5 22813
* 127 22814
= 22815 1
* 17 22809
+ 70 22817
* 127 22813
+ 163 22819
= 22820 1
+ 3724 22817
+ 6425 22819
= 22823 8969
= 22819 1
* 17 22808
+ 22826 69
* 127 22812
+ 22828 739
= 22829 1
+ 22513 69
+ 22528 739
= 22832 22537
refl 22831
law 22834
subst 22833 69 3103 11586 22835
+ 1 739
= 22829 22837
= 22828 1
* 17 3103
* 1 22840
* 5 21941
= 22842 59
= 21941 1
* 3103 17
spec 14305 17 14306
* 69 17
= 21947 5676
refl 22847
law 22849
subst 22848 69 3103 11586 22850
= 1 21947
spec 14315 17 14316
subst 22852 22847 22840 22853 22850
subst 22844 22847 22845 22851 22854
subst 22844 22845 22512 22846 22855
refl 22841
law 22857
subst 22843 22840 22512 22856 22858
* 3724 3103
spec 12319 3103 12320
* 70 3103
* 163 1823
= 22863 12273
refl 22862
law 22865
subst 22864 70 3724 8976 22866
= 1 22863
spec 12200 3103 12330
subst 22868 22862 22826 22869 22866
subst 22839 22862 22860 22867 22870
subst 22839 22860 22841 22861 22871
subst 22839 22841 22513 22859 22872
refl 22827
law 22874
subst 22838 22826 22513 22873 22875
subst 22830 22831 22526 22836 22876
+ 22812 1
* 127 22878
+ 22828 330
= 22879 22880
spec 21473 22808 21474
spec 22881 5 22882
subst 22825 22827 22526 22877 22883
refl 22822
law 22885
subst 22824 22817 22526 22884 22886
+ 1 22819
= 22820 22888
refl 22818
law 22890
subst 22889 70 3724 8976 22891
subst 22821 22822 22532 22887 22892
spec 21473 1 21474
spec 20716 22809 22894
subst 22816 22818 22532 22893 22895
subst 22816 22532 22515 22546 22896
= 22509 330
= 22508 1
+ 22809 1
+ 22813 5
= 22901 1
+ 22808 13
+ 22812 8
+ 5 22878
= 22904 22905
* 17 2462
+ 22907 8
+ 22907 1
+ 5 22909
= 22908 22910
all 22911
spec 34 22808 2679
spec 22912 1 22913
spec 22906 5 22914
+ 22808 8
+ 22812 18
= 22917 22878
refl 22916
law 22919
subst 22918 8 13 8396 22920
+ 22813 1
+ 22812 25
= 22922 22923
+ 22907 5
+ 22925 1
= 22926 22908
all 22927
spec 23 22808 2679
spec 22928 5 22929
spec 22924 1 22930
subst 22902 22916 22903 22921 22931
subst 22902 22903 22810 22915 22932
= 22508 13
= 22507 1
* 5 8964
* 17 9391
= 22937 1
+ 5 22808
spec 5721 22808 5722
* 5 3724
+ 8289 22941
* 17 6425
+ 11739 22943
= 22944 1
+ 5 22941
+ 17 22943
= 22947 25
= 22943 1
* 64 17
spec 21567 17 21568
* 59 17
* 69 127
= 22953 5676
refl 22952
law 22955
subst 22954 59 64 3727 22956
= 1 22953
spec 84 17 22595
subst 22958 22952 22941 22959 22956
subst 22949 22952 22950 22957 22960
subst 22949 22950 22808 22951 22961
refl 22946
law 22963
subst 22948 22941 22808 22962 22964
+ 1 22943
= 22944 22966
refl 22942
law 22968
subst 22967 8289 5 20726 22969
subst 22945 22946 22939 22965 22970
spec 20733 3724 20734
subst 22938 22942 22939 22971 22972
subst 22938 22939 22809 22940 22973
= 22507 70
refl 790
law 22976
subst 22975 789 8964 9007 22977
subst 22935 22936 22809 22974 22978
refl 791
law 22980
subst 22934 790 22809 22979 22981
subst 22899 22900 22810 22933 22982
refl 792
law 22984
subst 22898 791 22810 22983 22985
subst 22807 22811 22515 22897 22986
refl 793
law 22988
subst 22806 792 22515 22987 22989
subst 22511 22788 22727 22805 22990
subst 22511 22727 22516 22787 22991
subst 22511 22516 795 22726 22992
gen 22993
gen 22994
gen 22995
mp 799 22506 22996
intro 22997
* 17199 5
* 18064 1
s 23000
= 22999 23001
imp 23002 89
all 23003
imp 23004 89
imp 23005 89
all 23006
imp 23007 89
= 58 755
imp 23009 89
all 23010
spec 18820 208 2679
spec 655 1 2679
mp 655 23012 23013
= 128 142
imp 23015 89
all 23016
imp 23017 89
spec 12498 127 12499
= 10388 17
spec 804 5 2679
+ 183 5
= 1 23022
= 23022 1
+ 5690 5
= 23025 1
spec 8269 1 8274
subst 23026 7603 8359 8399 23027
= 23022 13
refl 7
law 23030
subst 23029 6 5688 5743 23031
subst 23024 8270 8359 23028 23032
subst 23023 7 8359 23033 23031
subst 10391 8359 7 23034 10398
subst 10391 7 17 2679 23035
mp 23020 23021 23036
intro 23037
mp 806 23019 23038
mp 23018 23039 2679
mp 1654 23014 23040
* 18962 5
s 22429
= 23042 23043
imp 23044 89
all 23045
imp 23046 89
imp 23047 89
all 23048
imp 23049 89
* 17199 1
* 17198 17198
* 17198 23052
s 23053
= 23051 23054
imp 23055 89
all 23056
= 298 17198
imp 23058 89
all 23059
imp 23060 89
spec 737 767 2679
= 298 945
imp 23063 89
all 23064
imp 23065 89
imp 302 23066
imp 13345 23067
spec 663 183 2679
spec 23068 755 23069
mp 13341 23070 20268
mp 2899 23071 2679
mp 23061 23062 23072
* 940 1066
s 23074
* 23075 5
s 22414
= 23076 23077
imp 23078 89
all 23079
imp 23080 89
imp 23081 89
all 23082
imp 23083 89
* 434 17
* 434 18961
* 23085 23086
+ 23087 5
* 18962 23088
= 23089 23043
imp 23090 89
all 23091
imp 23092 89
* 394 17198
* 3573 23094
+ 23095 1
spec 23082 23096 2679
* 17199 23096
* 18064 23095
s 23099
= 23098 23100
spec 23091 23095 2679
= 23089 1
* 17199 23095
+ 23104 23051
* 18962 23087
+ 23106 23042
= 23107 1
+ 23104 23054
* 18961 18961
* 18961 23110
s 23111
+ 23106 23112
= 23113 1
* 895 23095
s 23115
+ 23104 23116
* 18002 23087
s 23118
+ 23106 23119
= 23120 1
+ 17199 895
* 23122 23095
s 23123
+ 18962 18002
* 23125 23087
s 23126
* 1 23087
s 23128
= 23127 23129
= 1 18092
= 18092 1
+ 394 183
* 23133 591
s 23134
+ 434 394
* 23136 901
s 23137
= 23138 1
+ 17198 895
s 23140
= 1 23125
+ 18962 1
+ 18961 1
s 23144
= 23143 23145
spec 11 17198 2679
spec 23146 895 23147
refl 23122
law 23149
subst 23142 23122 23141 23148 23150
= 23138 208
* 23136 1
+ 948 695
= 23153 23154
+ 940 5
* 23156 1
+ 19546 59
= 23157 23158
all 23159
spec 80 394 2679
spec 23160 183 23161
spec 23155 591 23162
refl 23135
law 23164
subst 23152 23134 23140 23163 23165
subst 23139 23141 23122 23151 23166
s 3614
= 18092 23168
+ 394 17
s 23170
= 1 23136
addS 394 17
law 23173
refl 23133
law 23175
subst 23172 23133 23171 23174 23176
= 940 208
+ 434 127
= 1 23179
refl 23170
law 23181
subst 23180 23170 142 2679 23182
refl 434
law 23184
subst 23178 142 23170 23183 23185
subst 20861 23171 23133 23177 23186
refl 18064
law 23188
subst 23169 434 23133 23187 23189
subst 23132 23135 23122 23167 23190
subst 23131 18064 23122 23191 23189
refl 23124
law 23193
subst 23130 23122 18064 23192 23194
+ 23104 23115
s 23196
+ 23106 23118
s 23198
= 23199 208
= 1 23126
* 23125 1
* 18962 1
* 18002 1
+ 23203 23204
= 23202 23205
+ 23075 5
* 23207 1
* 23075 1
+ 23209 59
= 23208 23210
all 23211
spec 80 17199 2679
spec 23212 895 23213
spec 23206 23095 23214
refl 23123
law 23216
subst 23201 23123 23196 23215 23217
refl 23197
law 23219
subst 23200 23196 23123 23218 23220
addS 23104 23115
law 23222
subst 23121 23197 23124 23221 23223
subst 23121 23124 23100 23195 23224
+ 23106 208
= 23113 23226
= 1 23118
= 23118 1
* 183 3573
* 591 23094
* 23230 23231
* 901 23086
* 1 23233
= 23234 23111
* 394 23085
= 1 23236
= 23236 1
* 394 13417
* 394 17
* 434 23240
= 23241 948
refl 23239
law 23243
subst 23242 13417 591 2679 23244
+ 22812 6425
+ 3103 23246
+ 5 23247
= 1 23241
= 23241 1
* 7254 8241
* 7307 21275
= 23252 1
+ 8241 23246
+ 21275 1
+ 17 5667
= 23255 23256
spec 20611 3103 20612
spec 23257 23246 23258
* 51 8241
* 127 8241
+ 23260 23261
* 51 21275
* 142 21275
+ 23263 23264
= 23265 1
+ 8241 23261
+ 21275 23264
= 23268 23255
= 23264 1
+ 6425 22812
spec 9303 22812 9304
* 127 3103
+ 163 23273
* 142 1823
+ 161 23275
= 23276 1
+ 6425 23273
+ 1818 23275
= 23279 9301
= 23275 1
* 5 739
* 17 1686
= 23283 70
refl 23282
law 23285
subst 23284 739 1823 12282 23286
* 6425 17
spec 12197 17 12203
* 163 17
* 161 127
= 23291 5676
refl 23290
law 23293
subst 23292 163 6425 9373 23294
= 1 23291
spec 12212 17 12213
subst 23296 23290 23273 23297 23294
subst 23281 23290 23288 23295 23298
subst 23281 23288 23282 23289 23299
subst 23281 23282 22812 23287 23300
refl 23278
law 23302
subst 23280 23273 22812 23301 23303
+ 1 23275
= 23276 23305
refl 23274
law 23307
subst 23306 163 6425 9373 23308
subst 23277 23278 23271 23304 23309
* 142 25
+ 161 1592
= 23311 23312
* 755 8
+ 1557 1559
= 23314 23315
all 23316
spec 74 127 2679
spec 23317 5 23318
spec 23313 3103 23319
subst 23270 23274 23271 23310 23320
subst 23270 23271 23246 23272 23321
refl 23267
law 23323
subst 23269 23261 23246 23322 23324
+ 1 23264
= 23265 23326
= 23263 1
* 51 3103
+ 557 23329
+ 4876 22019
= 23331 1
+ 5 23329
+ 17 22019
= 23334 25
spec 56 3103 2679
refl 23333
law 23337
subst 23335 23329 3103 23336 23338
+ 1 22019
= 23331 23340
refl 23330
law 23342
subst 23341 557 5 6525 23343
subst 23332 23333 8241 23339 23344
spec 22039 3103 22040
subst 23328 23330 8241 23345 23346
refl 23262
law 23348
subst 23327 23260 8241 23347 23349
subst 23266 23267 23254 23325 23350
spec 22129 8241 22130
subst 23253 23262 23254 23351 23352
subst 23253 23254 23248 23259 23353
* 7254 13417
* 7307 23240
= 23356 22127
= 23240 1
* 5690 5
* 7254 17
= 23360 1
+ 557 69
+ 4876 739
= 23363 1
+ 5 69
+ 17 739
= 23366 25
refl 23365
law 23368
subst 23367 69 3103 11586 23369
= 23363 22837
refl 23362
law 23372
subst 23371 557 5 6525 23373
subst 23364 23365 8241 23370 23374
= 22109 22112
spec 5712 17 5713
spec 23376 5 23377
subst 23361 23362 8241 23375 23378
= 23240 3724
refl 13417
law 23381
subst 23380 183 5690 7297 23382
subst 23358 23359 8241 23379 23383
refl 23355
law 23385
subst 23357 13417 8241 23384 23386
* 1 23240
= 23241 23388
subst 23389 394 7254 21624 23244
subst 23250 23355 23251 23387 23390
subst 23250 23251 23248 23354 23391
subst 23249 23239 23248 23392 23244
+ 5 6425
* 5690 23394
+ 17 1818
* 7254 23396
= 23397 1
+ 3103 22812
+ 23394 23399
+ 1823 22907
+ 23396 23401
= 23402 1
+ 6425 23399
+ 5 23404
+ 1818 23401
+ 17 23406
= 23407 25
= 23406 1
+ 3103 23271
+ 1818 22907
+ 1823 23411
= 23412 5667
refl 23410
law 23414
subst 23413 23271 23246 23272 23415
+ 1818 5667
+ 1823 9301
= 23417 23418
spec 9316 3103 9317
spec 23419 22812 23420
subst 23409 23410 23247 23416 23421
refl 23405
law 23423
subst 23408 23404 23247 23422 23424
+ 23396 1
+ 17 9301
= 23426 23427
spec 20611 6425 20612
spec 23428 23399 23429
subst 23403 23405 23248 23425 23430
* 51 23394
* 17 23394
+ 23432 23433
* 51 23396
* 127 23396
+ 23435 23436
= 23437 1
+ 23394 23433
+ 23396 23436
= 23440 23426
= 23436 1
+ 69 22943
* 127 1818
+ 739 23444
= 23445 1
+ 3103 22943
+ 1823 23444
= 23448 5667
= 23444 1
* 3103 127
spec 14305 127 14306
* 739 142
= 23453 4496
refl 22953
law 23455
subst 23454 69 3103 11586 23456
= 1 23453
spec 14315 127 14316
subst 23458 22953 22943 23459 23456
subst 23450 22953 23451 23457 23460
subst 23450 23451 22812 23452 23461
refl 23447
law 23463
subst 23449 22943 22812 23462 23464
+ 1 23444
= 23445 23466
refl 23443
law 23468
subst 23467 69 3103 11586 23469
subst 23446 23447 23399 23465 23470
* 127 25
+ 739 330
= 23472 23473
spec 21473 5 21474
spec 23474 6425 23475
subst 23442 23443 23399 23471 23476
refl 23439
law 23478
subst 23441 23433 23399 23477 23479
+ 1 23436
= 23437 23481
= 23435 1
+ 557 22655
* 51 1818
+ 4876 23485
= 23486 1
+ 5 22655
+ 17 23485
= 23489 25
spec 56 6425 2679
refl 23488
law 23492
subst 23490 22655 6425 23491 23493
+ 1 23485
= 23486 23495
refl 23484
law 23497
subst 23496 557 5 6525 23498
subst 23487 23488 23394 23494 23499
spec 22039 6425 22040
subst 23483 23484 23394 23500 23501
refl 23434
law 23503
subst 23482 23432 23394 23502 23504
subst 23438 23439 23400 23480 23505
spec 23376 23394 23377
subst 23398 23434 23400 23506 23507
subst 23398 23400 23248 23431 23508
* 5690 3573
* 7254 23085
= 23511 22109
= 23085 1
* 7254 5
* 7307 17
= 23515 1
+ 557 163
+ 4876 161
= 23518 1
+ 5 163
+ 17 161
= 23521 25
refl 23520
law 23523
subst 23522 163 6425 9373 23524
+ 1 161
= 23518 23526
refl 23517
law 23528
subst 23527 557 5 6525 23529
subst 23519 23520 23394 23525 23530
spec 22129 5 22130
subst 23516 23517 23394 23531 23532
= 23085 3724
refl 3573
law 23535
subst 23534 394 7254 21624 23536
subst 23513 23514 23394 23533 23537
refl 23510
law 23539
subst 23512 3573 23394 23538 23540
* 1 23085
= 23236 23542
refl 23230
law 23544
subst 23543 183 5690 7297 23545
subst 23238 23510 23395 23541 23546
subst 23238 23395 23248 23509 23547
subst 23238 23248 23239 23393 23548
subst 23238 23239 17198 23245 23549
subst 23237 23230 17198 23550 23545
* 18961 1
= 23552 23111
= 1 23233
= 23233 1
* 591 394
* 23556 17198
* 901 434
* 23558 18961
* 1 18961
= 23559 23560
spec 3615 394 3616
refl 23557
law 23563
subst 23561 23556 17198 23562 23564
= 1 23559
* 23558 1
* 901 948
= 23567 23568
spec 3651 394 3652
spec 23569 17198 23570
subst 23566 23557 23231 23571 23564
subst 23555 23557 23052 23565 23572
refl 23231
law 23574
subst 23554 23231 23052 23573 23575
refl 23053
law 23577
subst 23553 23052 23231 23576 23578
subst 23235 17198 23230 23551 23579
* 23085 1
* 18002 23581
* 23236 3271
= 23582 23583
* 18048 59
* 945 3299
= 23585 23586
all 23587
* 16061 59
* 1303 70
= 23589 23590
all 23591
all 23592
spec 745 183 2679
spec 23593 591 23594
spec 23588 3573 23595
spec 23584 23094 23596
subst 23229 23232 23053 23580 23597
refl 23115
law 23599
subst 23228 23115 23053 23598 23600
refl 23109
law 23602
subst 23227 23053 23115 23601 23603
subst 23114 23117 23100 23225 23604
+ 23106 1
= 23107 23606
refl 23105
law 23608
subst 23607 23051 23054 2679 23609
subst 23108 23109 23100 23605 23610
+ 23087 1
* 18962 23612
+ 23106 23203
= 23613 23614
* 23075 8
+ 23076 23209
= 23616 23617
all 23618
spec 74 17199 2679
spec 23619 23095 23620
spec 23615 1 23621
subst 23103 23105 23100 23611 23622
mp 23101 23102 23623
intro 23624
mp 23093 23097 23625
intro 23626
mp 23084 2679 23627
intro 23628
gen 23629
mp 23057 23073 23630
intro 23631
dne 23632
mp 23050 2679 23633
intro 23634
gen 23635
mp 23011 23041 23636
intro 23637
dne 23638
mp 23008 2679 23639
intro 23640
gen 23641
mp 316 2679 23642
intro 23643
dne 23644
intro 23645
intro 23646
intro 23647
intro 23648
gen 23649
gen 23650
gen 23651
gen 23652
mp 788 22998 23653
intro 23654
* 1686 69
= 23656 1
* 127 83
* 127 69
* 142 23659
= 23660 1
* 127 21566
* 161 163
= 1 23663
spec 12212 70 12213
refl 741
law 23666
subst 23664 741 23662 23665 23667
= 23660 1592
= 23659 1
* 17 163
= 1 23671
= 23671 1
= 23671 70
refl 21566
law 23675
subst 23674 70 3724 8976 23676
subst 23673 22941 22808 22962 23677
subst 23672 21566 22808 23678 23676
* 17 64
= 23273 1
* 1 69
= 23282 59
refl 23682
law 23684
subst 23683 69 3103 11586 23685
* 3724 5
spec 12319 5 12320
* 70 5
= 23290 3724
refl 23689
law 23691
subst 23690 70 3724 8976 23692
= 1 23290
spec 12200 5 12330
subst 23694 23689 23680 23695 23692
subst 23681 23689 23687 23693 23696
subst 23681 23687 23682 23688 23697
subst 23681 23682 22808 23686 23698
= 23659 330
refl 83
law 23701
subst 23700 59 64 3727 23702
subst 23670 23680 22808 23699 23703
subst 23670 22808 21566 23679 23704
refl 23658
law 23706
subst 23669 83 21566 23705 23707
subst 23661 23662 741 23668 23708
spec 21955 59 21956
subst 23657 23658 741 23709 23710
gen 23711
gen 23712
gen 23713
gen 23714
mp 746 23655 23715
intro 23716
* 17 470
s 23718
= 13420 23719
imp 23720 89
all 23721
imp 23722 89
s 59
* 6 23724
= 23725 732
spec 23721 23724 2679
s 64
* 208 23728
* 1 1
* 1 23730
s 23731
= 23729 23732
* 6 5
s 23734
* 599 23735
= 23736 1
+ 23730 23731
+ 23730 23738
+ 23730 23739
+ 1 23740
+ 1 23741
+ 1 23742
+ 51 23743
+ 51 23744
* 208 208
* 208 23746
s 23747
* 6 368
s 23749
= 1 23750
= 23750 1
+ 23744 51
+ 365 731
+ 365 23754
+ 365 23755
+ 5 23756
+ 5 23757
+ 5 23758
+ 51 23759
+ 23760 51
= 23761 1
+ 23743 51
+ 51 23763
+ 23759 51
+ 51 23765
= 23766 298
= 23765 1
+ 51 23742
+ 1 23769
spec 7604 23742 7606
+ 23742 51
+ 1 23772
+ 23758 51
+ 5 23774
= 23775 8
= 23774 1
+ 51 23741
+ 1 23778
spec 7604 23741 7606
+ 23741 51
+ 1 23781
+ 23757 51
+ 5 23783
= 23784 8
= 23783 1
+ 51 23740
+ 1 23787
spec 7604 23740 7606
+ 23740 51
+ 1 23790
+ 23756 51
+ 5 23792
= 23793 8
= 23792 1
+ 51 23739
+ 23730 23796
+ 365 298
+ 51 374
= 23798 23799
+ 470 8
+ 5 471
= 23801 23802
all 23803
spec 34 23730 2679
spec 23804 51 23805
spec 23800 23739 23806
+ 23739 51
+ 23730 23808
+ 23755 51
+ 365 23810
= 23811 374
= 23810 1
+ 51 23738
+ 23730 23814
spec 23800 23738 23806
+ 23738 51
+ 23730 23817
+ 23754 51
+ 365 23819
= 23820 374
= 23819 1
+ 51 23731
+ 23730 23823
spec 23800 23731 23806
+ 23731 51
+ 23730 23826
+ 731 51
+ 365 23828
= 23829 374
+ 731 1
+ 1 731
= 23831 23832
spec 15 23731 2679
spec 23833 51 23834
refl 23827
law 23836
subst 23830 23826 23823 23835 23837
+ 23754 1
+ 365 23831
= 23839 23840
+ 470 5
+ 23842 1
= 23843 23801
all 23844
spec 23 23730 2679
spec 23845 23731 23846
spec 23841 51 23847
subst 23822 23827 23824 23838 23848
subst 23822 23824 23814 23825 23849
refl 23818
law 23851
subst 23821 23817 23814 23850 23852
+ 23755 1
+ 365 23839
= 23854 23855
spec 23845 23738 23846
spec 23856 51 23857
subst 23813 23818 23815 23853 23858
subst 23813 23815 23796 23816 23859
refl 23809
law 23861
subst 23812 23808 23796 23860 23862
+ 23756 1
+ 365 23854
= 23864 23865
spec 23845 23739 23846
spec 23866 51 23867
subst 23795 23809 23797 23863 23868
subst 23795 23797 23787 23807 23869
refl 23791
law 23871
subst 23794 23790 23787 23870 23872
+ 23757 1
+ 5 23864
= 23874 23875
spec 22 23740 7617
spec 23876 51 23877
subst 23786 23791 23788 23873 23878
subst 23786 23788 23778 23789 23879
refl 23782
law 23881
subst 23785 23781 23778 23880 23882
+ 23758 1
+ 5 23874
= 23884 23885
spec 22 23741 7617
spec 23886 51 23887
subst 23777 23782 23779 23883 23888
subst 23777 23779 23769 23780 23889
refl 23773
law 23891
subst 23776 23772 23769 23890 23892
+ 23759 1
+ 5 23884
= 23894 23895
spec 22 23742 7617
spec 23896 51 23897
subst 23768 23773 23770 23893 23898
subst 23768 23770 23744 23771 23899
refl 23764
law 23901
subst 23767 23763 23744 23900 23902
+ 23760 1
+ 51 23894
= 23904 23905
spec 8272 23743 8273
spec 23906 51 23907
subst 23762 23764 23745 23903 23908
s 23744
= 1 23761
+ 23744 0
s 23912
+ 23760 0
s 23914
= 23915 208
add0 23744
law 23917
refl 23913
law 23919
subst 23916 23912 23744 23918 23920
addS 23744 0
law 23922
subst 23762 23913 23910 23921 23923
refl 23753
law 23925
subst 23911 23753 23910 23924 23926
= 23750 208
= 23749 1
+ 1 23730
+ 1 23930
+ 51 23931
* 298 23932
+ 5 365
+ 5 23934
+ 51 23935
* 5688 23936
= 23937 1
+ 1 23739
+ 23932 23939
+ 5 23755
+ 23936 23941
= 23942 1
+ 23931 23939
+ 51 23944
+ 23935 23941
+ 51 23946
= 23947 298
= 23946 1
+ 23930 23939
+ 1 23950
+ 23934 23941
+ 5 23952
= 23953 8
= 23952 1
+ 23730 23939
+ 1 23956
+ 365 23941
+ 5 23958
= 23959 8
+ 365 8
+ 5 374
= 23961 23962
spec 23804 1 23805
spec 23963 23739 23964
refl 23957
law 23966
subst 23960 23956 23741 23965 23967
+ 23934 1
= 23969 23962
spec 22 23730 7617
spec 23970 23939 23971
subst 23955 23957 23742 23968 23972
refl 23951
law 23974
subst 23954 23950 23742 23973 23975
+ 23935 1
+ 5 23969
= 23977 23978
spec 22 23930 7617
spec 23979 23939 23980
subst 23949 23951 23743 23976 23981
refl 23945
law 23983
subst 23948 23944 23743 23982 23984
+ 23936 1
+ 51 23977
= 23986 23987
spec 8272 23931 8273
spec 23988 23939 23989
subst 23943 23945 23744 23985 23990
* 51 23932
* 1 23932
+ 23992 23993
* 51 23936
* 5 23936
+ 23995 23996
= 23997 1
+ 23932 23993
+ 23936 23996
= 24000 23986
= 23996 1
* 1 23931
+ 52 24003
* 5 23935
+ 8289 24005
= 24006 1
+ 1 24003
+ 5 24005
= 24009 8
= 24005 1
* 1 23930
+ 23730 24012
* 5 23934
+ 365 24014
= 24015 374
* 5 8
+ 365 59
= 24017 24018
spec 73 1 8299
spec 24019 23730 24020
refl 24013
law 24022
subst 24016 24012 23738 24021 24023
spec 24019 23930 24020
subst 24011 24013 23739 24024 24025
refl 24008
law 24027
subst 24010 24003 23739 24026 24028
+ 1 24005
= 24006 24030
refl 24004
law 24032
subst 24031 52 1 8292 24033
subst 24007 24008 23939 24029 24034
spec 8298 23931 8300
subst 24002 24004 23939 24035 24036
refl 23999
law 24038
subst 24001 23993 23939 24037 24039
+ 1 23996
= 23997 24041
= 23995 1
* 51 23931
+ 350 24044
* 51 23935
+ 350 24046
= 24047 1
+ 51 24044
+ 51 24046
= 24050 298
= 24046 1
* 51 23930
+ 55 24053
* 51 23934
+ 557 24055
= 24056 1
+ 1 24053
+ 5 24055
= 24059 8
= 24055 1
* 51 23730
+ 55 24062
* 51 365
+ 557 24064
= 24065 1
+ 1 24062
+ 5 24064
= 24068 8
spec 56 23730 2679
refl 24067
law 24071
subst 24069 24062 23730 24070 24072
+ 1 24064
= 24065 24074
refl 24063
law 24076
subst 24075 55 1 21203 24077
subst 24066 24067 23930 24073 24078
spec 8331 1 8332
spec 8330 23730 24080
subst 24061 24063 23930 24079 24081
refl 24058
law 24083
subst 24060 24053 23930 24082 24084
+ 1 24055
= 24056 24086
refl 24054
law 24088
subst 24087 55 1 21203 24089
subst 24057 24058 23931 24085 24090
spec 8330 23930 24080
subst 24052 24054 23931 24091 24092
refl 24049
law 24094
subst 24051 24044 23931 24093 24095
+ 1 24046
= 24047 24097
refl 24045
law 24099
subst 24098 350 51 8320 24100
subst 24048 24049 23932 24096 24101
spec 8327 23931 8333
subst 24043 24045 23932 24102 24103
refl 23994
law 24105
subst 24042 23992 23932 24104 24106
subst 23998 23999 23940 24040 24107
spec 5711 23932 6443
subst 23938 23994 23940 24108 24109
subst 23938 23940 23744 23991 24110
* 298 23746
* 5688 368
= 24113 5709
= 368 1
* 298 298
* 5688 5688
= 24117 1
+ 298 23930
spec 8271 23930 9339
* 1 298
+ 8325 24121
* 5 5688
+ 8277 24123
= 24124 1
+ 298 24121
+ 5688 24123
= 24127 8270
= 24123 1
+ 52 23730
+ 8289 365
+ 1 365
= 24131 24132
refl 24130
law 24134
subst 24133 52 1 8292 24135
spec 8298 1 8300
subst 24129 24130 23930 24136 24137
refl 24126
law 24139
subst 24128 24121 23930 24138 24140
+ 1 24123
= 24124 24142
= 8277 1
= 8309 1
+ 51 55
= 8312 298
refl 24146
law 24148
subst 24147 55 1 21203 24149
+ 1 557
= 8309 24151
refl 8326
law 24153
subst 24152 350 51 8320 24154
subst 24145 24146 298 24150 24155
spec 8327 1 8333
subst 24144 8326 298 24156 24157
refl 24122
law 24159
subst 24143 8325 298 24158 24160
subst 24125 24126 24119 24141 24161
spec 5711 298 6443
subst 24118 24122 24119 24162 24163
subst 24118 24119 23932 24120 24164
* 298 208
* 5688 6
= 24167 5709
refl 24166
law 24169
subst 24168 208 298 6468 24170
* 1 6
= 368 24172
refl 23746
law 24174
subst 24173 208 298 6468 24175
subst 24115 24166 24116 24171 24176
subst 24115 24116 23932 24165 24177
refl 24112
law 24179
subst 24114 23746 23932 24178 24180
* 1 368
= 23749 24182
refl 23747
law 24184
subst 24183 208 298 6468 24185
subst 23929 24112 23933 24181 24186
subst 23929 23933 23744 24111 24187
refl 23748
law 24189
subst 23928 23747 23744 24188 24190
subst 23752 23910 23753 23927 24191
subst 23752 23753 23745 23909 24192
subst 23751 23748 23745 24193 24190
+ 51 23930
* 9286 24195
+ 51 23934
* 9288 24197
= 24198 1
+ 1 23939
+ 51 24200
+ 24195 24201
+ 5 23941
+ 51 24203
+ 24197 24204
= 24205 1
+ 23930 24201
+ 51 24207
+ 23934 24204
+ 51 24209
= 24210 298
= 24209 1
+ 23730 24201
+ 1 24213
+ 365 24204
+ 5 24215
= 24216 8
= 24215 1
+ 23730 24200
+ 51 24219
+ 365 24203
+ 51 24221
= 24222 298
= 24221 1
spec 23963 23939 23964
subst 24224 23957 23742 23968 24225
refl 24220
law 24227
subst 24223 24219 23742 24226 24228
spec 23800 24200 23806
subst 24218 24220 23769 24229 24230
refl 24214
law 24232
subst 24217 24213 23769 24231 24233
spec 23970 24201 23971
subst 24212 24214 23770 24234 24235
subst 24212 23770 23744 23771 24236
refl 24208
law 24238
subst 24211 24207 23744 24237 24239
+ 24197 1
+ 51 23969
= 24241 24242
spec 8272 23930 8273
spec 24243 24201 24244
subst 24206 24208 23745 24240 24245
* 51 24195
* 298 24195
+ 24247 24248
* 51 24197
* 5688 24197
+ 24250 24251
= 24252 1
+ 24195 24248
+ 24197 24251
= 24255 24241
= 24251 1
+ 1 23738
+ 24195 24258
+ 5 23754
+ 24197 24260
= 24261 1
+ 23930 24258
+ 51 24263
+ 23934 24260
+ 51 24265
= 24266 298
= 24265 1
+ 23730 24258
+ 1 24269
+ 365 24260
+ 5 24271
= 24272 8
spec 23963 23738 23964
refl 24270
law 24275
subst 24273 24269 23939 24274 24276
spec 23970 24258 23971
subst 24268 24270 24200 24277 24278
refl 24264
law 24280
subst 24267 24263 24200 24279 24281
spec 24243 24258 24244
subst 24262 24264 24201 24282 24283
* 1 24195
+ 24247 24285
* 5 24197
+ 24250 24287
= 24288 1
+ 24195 24285
+ 24197 24287
= 24291 24241
= 24287 1
+ 52 24012
+ 8289 24014
= 24295 1
+ 1 24012
+ 5 24014
= 24298 8
refl 24297
law 24300
subst 24299 24012 23738 24021 24301
+ 1 24014
= 24295 24303
refl 24294
law 24305
subst 24304 52 1 8292 24306
subst 24296 24297 24258 24302 24307
spec 8298 23930 8300
subst 24293 24294 24258 24308 24309
refl 24290
law 24311
subst 24292 24285 24258 24310 24312
+ 1 24287
= 24288 24314
= 24250 1
+ 350 24053
+ 350 24055
= 24318 1
+ 51 24053
+ 51 24055
= 24321 298
refl 24320
law 24323
subst 24322 24053 23930 24082 24324
= 24318 24086
refl 24317
law 24327
subst 24326 350 51 8320 24328
subst 24319 24320 24195 24325 24329
spec 8327 23930 8333
subst 24316 24317 24195 24330 24331
refl 24286
law 24333
subst 24315 24247 24195 24332 24334
subst 24289 24290 24259 24313 24335
spec 5711 24195 6443
subst 24257 24286 24259 24336 24337
subst 24257 24259 24201 24284 24338
refl 24254
law 24340
subst 24256 24248 24201 24339 24341
+ 1 24251
= 24252 24343
refl 24249
law 24345
subst 24344 24247 24195 24332 24346
subst 24253 24254 24202 24342 24347
* 9288 1
+ 55 5709
= 24349 24350
spec 5712 298 5713
spec 24351 24195 24352
subst 24199 24249 24202 24348 24353
subst 24199 24202 23745 24246 24354
* 208 1
s 24356
* 9286 24357
* 9288 23735
= 24359 24349
= 23735 1
+ 23930 51
+ 23934 51
= 24363 1
+ 51 23730
+ 1 24365
spec 7604 23730 7606
+ 23730 51
+ 1 24368
+ 365 51
+ 5 24370
= 24371 8
= 374 24132
spec 15 23730 2679
spec 24373 51 24374
refl 24369
law 24376
subst 24372 24368 24365 24375 24377
spec 23970 51 23971
subst 24364 24369 24366 24378 24379
subst 24364 24366 24195 24367 24380
s 23930
= 1 24363
+ 23930 0
s 24384
+ 23934 0
s 24386
= 24387 208
add0 23930
law 24389
refl 24385
law 24391
subst 24388 24384 23930 24390 24392
addS 23930 0
law 24394
subst 24364 24385 24382 24393 24395
refl 24362
law 24397
subst 24383 24362 24382 24396 24398
= 23735 208
= 23734 1
* 298 1
* 5688 5
= 24403 1
+ 55 23730
+ 557 365
= 24406 24132
refl 24405
law 24408
subst 24407 55 1 21203 24409
spec 5711 1 6443
subst 24404 24405 23930 24410 24411
= 23734 64
refl 24356
law 24414
subst 24413 208 298 6468 24415
subst 24401 24402 23930 24412 24416
refl 24357
law 24418
subst 24400 24356 23930 24417 24419
subst 24361 24382 24362 24399 24420
subst 24361 24362 24195 24381 24421
refl 24358
law 24423
subst 24360 24357 24195 24422 24424
* 1 23735
= 23736 24426
* 9276 24357
refl 24428
law 24429
subst 24427 9276 9286 9365 24430
subst 23737 24358 24196 24425 24431
subst 23737 24196 23745 24355 24432
subst 23737 23745 23748 24194 24433
subst 23733 208 5 15510 24434
mp 23726 23727 24435
intro 24436
mp 23723 2679 24437
intro 24438
gen 24439
mp 211 15503 24440
intro 24441
dne 24442
intro 24443
gen 24444
mp 738 23717 24445
intro 24446
spec 213 1 2679
mp 207 24448 13681
intro 24449
gen 24450
mp 730 24447 24451
intro 24452
imp 717 89
all 24454
= 19347 17
imp 24456 89
all 24457
imp 24458 89
imp 24459 89
imp 993 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
spec 707 6514 2679
spec 24465 17 24466
imp 1001 89
all 24468
imp 24469 89
spec 24468 1 2679
imp 19354 1001
* 768 1
+ 24473 5
= 24474 591
imp 24475 89
all 24476
imp 24477 89
imp 24478 89
imp 16892 24479
imp 24480 89
imp 24481 16901
all 24482
= 710 901
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
imp 581 24488
imp 24489 89
= 901 583
imp 24491 89
all 24492
imp 24493 89
imp 24494 89
imp 581 24495
imp 24496 89
imp 24490 24497
all 24498
all 24499
spec 721 127 2679
spec 24500 17 24501
spec 24483 5 24502
spec 24472 1 24503
mp 717 24504 2679
mp 590 24471 24505
intro 24506
mp 24470 2679 24507
intro 24508
gen 24509
mp 24455 24467 24510
intro 24511
dne 24512
gen 24513
gen 24514
gen 24515
mp 728 24453 24516
intro 24517
mp 716 2679 19493
intro 24519
dne 24520
mp 581 2679 24521
mp 714 2679 2679
intro 24523
intro 24524
mp 716 2679 24525
intro 24526
dne 24527
spec 847 1 2679
= 1 19506
subst 24530 710 142 2679 19514
subst 13397 710 583 19515 24531
mp 584 24529 24532
intro 24533
mp 849 2679 24534
intro 24535
gen 24536
mp 713 24528 24537
intro 24538
dne 24539
mp 587 24522 24540
intro 24541
intro 24542
gen 24543
gen 24544
gen 24545
gen 24546
mp 722 24518 24547
intro 24548
= 696 183
imp 24550 89
all 24551
imp 24552 89
imp 24553 89
imp 694 24554
imp 24555 89
imp 24556 89
all 24557
imp 24558 89
imp 706 24559
all 24560
= 15511 0
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
imp 2677 24566
imp 24567 89
imp 24568 89
all 24569
imp 24570 89
ind 706
+ 58 0
= 24573 0
imp 24574 89
all 24575
imp 24576 89
imp 24577 89
imp 655 24578
imp 24579 89
spec 24569 0 2679
mp 655 2679 23013
* 208 0
+ 24583 0
= 24584 0
spec 24575 0 2679
* 6 0
+ 24587 0
= 24588 1
mul0 208
law 24590
add0 24583
law 24592
subst 24589 24583 0 24591 24593
mp 24585 24586 24594
intro 24595
mp 24577 24582 24596
intro 24597
mp 24580 24581 24598
intro 24599
mp 24571 24572 24600
+ 948 5
= 24602 394
imp 24603 89
all 24604
imp 24605 89
imp 24606 89
imp 12490 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
mp 700 2679 2679
intro 24613
intro 24614
mp 702 2679 24615
intro 24616
dne 24617
+ 19546 5
= 24619 434
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 15537 24624
imp 24625 89
imp 24626 89
all 24627
imp 24628 89
= 6 394
imp 24630 89
= 9730 434
imp 24632 89
all 24633
imp 24634 89
+ 948 183
= 24636 394
imp 24637 89
all 24638
imp 24639 89
imp 24640 89
imp 24635 24641
imp 24642 89
spec 24627 6 2679
imp 5719 89
imp 24645 9755
imp 2706 24646
spec 225 6 2679
spec 24647 394 24648
mp 18698 24649 2679
mp 24631 24650 2679
mp 24635 2679 24651
+ 695 6
= 24653 183
spec 24638 1 2679
+ 945 183
= 24656 1
s 696
s 19536
= 24659 208
refl 24658
law 24661
subst 24660 696 17 2679 24662
addS 695 5
law 24664
subst 24657 24658 183 24663 24665
mp 24654 24655 24666
intro 24667
mp 24640 24652 24668
intro 24669
mp 24643 24644 24670
intro 24671
mp 24629 2679 24672
intro 24673
+ 948 0
= 24675 394
imp 24676 89
all 24677
imp 24678 89
imp 24679 89
imp 13345 24680
imp 24681 89
spec 24627 0 2679
spec 655 127 2679
mp 13345 2679 24684
* 394 208
+ 24686 0
= 24687 183
spec 24677 208 2679
+ 19960 0
= 24690 1
+ 695 394
= 19805 1
+ 64 1
+ 64 183
= 24694 24695
= 1 434
subst 5680 6 394 2679 5682
refl 394
law 24699
subst 24697 394 6 24698 24700
+ 58 6
refl 24702
law 24703
subst 24696 6 394 24701 24704
subst 24693 24653 183 24666 24705
mulS 394 1
law 24707
add0 24686
law 24709
subst 24691 24686 24692 24708 24710
subst 24691 24692 183 24706 24711
mp 24688 24689 24712
intro 24713
mp 24679 24685 24714
intro 24715
mp 24682 24683 24716
intro 24717
mp 24629 2679 24718
intro 24719
mp 24631 24674 24720
intro 24721
dne 24722
mp 24629 2679 24723
intro 24724
gen 24725
mp 699 24618 24726
intro 24727
dne 24728
intro 24729
mp 702 2679 19696
intro 24731
dne 24732
mp 694 24730 24733
mp 24612 2679 24734
intro 24735
gen 24736
mp 705 2679 24737
intro 24738
dne 24739
intro 24740
gen 24741
mp 24561 24601 24742
gen 24743
mp 708 24549 24744
intro 24745
= 8 394
imp 24747 89
all 24748
imp 24749 89
imp 24750 258
imp 302 24751
all 24752
imp 24753 680
imp 24754 89
imp 24755 89
imp 302 24756
imp 24757 89
imp 24758 89
all 24759
imp 24760 89
imp 688 24761
all 24762
imp 1444 258
imp 302 24764
all 24765
imp 24766 215
imp 24767 89
imp 24768 89
imp 302 24769
imp 24770 89
imp 24771 89
all 24772
imp 24773 89
ind 688
= 59 183
imp 24776 89
all 24777
imp 24778 89
imp 1444 24779
imp 302 24780
all 24781
imp 117 89
imp 24782 24783
imp 24784 89
imp 24785 89
imp 655 24786
imp 24787 89
spec 24772 208 2679
= 298 0
imp 24790 89
all 24791
imp 24792 89
spec 196 0 2679
spec 2917 1 2918
spec 2916 0 24795
mp 302 24796 2679
mp 1444 24797 2679
mp 24793 24794 24798
intro 24799
dne 24800
intro 24801
intro 24802
gen 24803
mp 24782 2679 24804
mp 117 24805 9863
intro 24806
mp 24785 24582 24807
intro 24808
mp 24788 24789 24809
intro 24810
mp 24774 24775 24811
= 8 434
imp 24813 89
all 24814
imp 24815 89
imp 24816 258
imp 302 24817
all 24818
imp 1012 89
imp 24819 24820
imp 24821 89
imp 24822 89
imp 302 24823
imp 24824 89
imp 24825 89
all 24826
imp 24827 89
* 5 183
= 298 24829
imp 24830 89
all 24831
imp 24832 89
* 17 394
= 59 24834
imp 24835 89
all 24836
imp 24837 89
imp 24750 24838
imp 302 24839
all 24840
= 128 24829
imp 24842 89
all 24843
imp 24844 89
imp 24845 89
imp 24841 24846
imp 24847 89
imp 24848 89
imp 24833 24849
imp 24850 89
spec 24826 24172 2679
spec 663 1 2679
spec 662 6 24853
mp 302 24854 2679
spec 655 5 2679
mp 13700 24855 24856
mp 24833 2679 24857
imp 5680 89
spec 11724 183 11726
imp 754 510
imp 302 24861
spec 24862 1 2679
mp 302 24863 2679
spec 246 17 12491
spec 224 183 22394
mp 24750 24866 2679
mp 24859 24867 2679
mp 694 24865 24868
mp 676 24864 24869
mp 258 24860 24870
mp 24838 2679 24871
intro 24872
= 64 24829
spec 24836 5 2679
= 3724 24834
subst 261 1 183 2679 4728
* 1 394
= 695 24878
spec 66 183 2679
spec 24879 5 24880
subst 24876 183 1 24877 24881
mp 24874 24875 24882
intro 24883
mp 24838 2679 24884
intro 24885
mp 24859 24873 24886
intro 24887
dne 24888
intro 24889
intro 24890
gen 24891
mp 24841 2679 24892
= 8 24829
imp 24894 89
all 24895
imp 24896 89
spec 18508 1 18509
spec 20188 24172 24898
mp 136 24899 2679
spec 308 1 2679
spec 307 6 24901
mp 13700 24902 24856
mp 24897 24900 24903
mp 24845 24893 24904
intro 24905
mp 24848 24858 24906
intro 24907
mp 24851 24852 24908
intro 24909
intro 24910
mp 136 2679 2679
intro 24912
intro 24913
mp 681 2679 24914
intro 24915
dne 24916
mp 136 24911 24917
intro 24918
mp 679 2679 2679
intro 24920
intro 24921
mp 681 2679 24922
intro 24923
dne 24924
mp 679 24919 24925
intro 24926
mp 682 2679 2679
intro 24928
intro 24929
mp 684 2679 24930
intro 24931
dne 24932
mp 682 24927 24933
intro 24934
mp 684 2679 18664
intro 24936
dne 24937
mp 302 24935 24938
intro 24939
mp 685 24940 2679
mp 24828 2679 24941
intro 24942
gen 24943
mp 687 2679 24944
intro 24945
dne 24946
intro 24947
gen 24948
mp 24763 24812 24949
gen 24950
mp 690 24746 24951
intro 24952
= 1592 739
imp 24954 89
all 24955
imp 24956 89
* 127 64
= 24958 69
spec 24955 64 2679
* 142 3103
= 24961 1
* 330 5
* 1590 17
= 24964 3724
refl 24963
law 24966
subst 24965 330 17 2679 24967
= 1 24964
spec 12302 5 12303
subst 24969 24963 24958 24970 24967
subst 24962 24963 69 24968 24971
mp 24959 24960 24972
intro 24973
mp 24957 2679 24974
intro 24975
gen 24976
mp 333 2679 24977
intro 24978
dne 24979
intro 24980
gen 24981
gen 24982
gen 24983
mp 672 24953 24984
intro 24985
+ 350 1
= 24987 69
imp 24988 89
all 24989
imp 24990 89
= 24987 5
imp 24992 89
all 24993
imp 24994 89
imp 24995 302
imp 354 24996
spec 2917 350 2918
spec 24997 59 24998
= 51 350
imp 11019 302
spec 125 51 2679
spec 25001 350 25002
= 1 350
refl 350
law 25005
subst 25004 350 51 8320 25006
mp 25000 25003 25007
mp 354 24999 25008
= 24987 163
imp 25010 89
all 25011
imp 25012 89
imp 302 25013
imp 876 25014
= 20248 1590
imp 25016 89
all 25017
imp 25018 89
imp 123 25019
imp 750 25020
all 25021
spec 20263 5 20264
spec 25022 51 25023
spec 25015 1 25024
mp 443 25025 2679
mp 302 25026 2679
mp 24991 25009 25027
intro 25028
intro 25029
gen 25030
gen 25031
mp 664 24986 25032
intro 25033
gen 13706
mp 656 25034 25035
intro 25036
= 0 564
imp 25038 89
all 25039
imp 25040 89
imp 25041 89
imp 562 25042
imp 25043 89
= 0 609
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
imp 607 25049
imp 25050 89
imp 2071 25051
imp 2071 89
= 0 623
imp 25054 89
all 25055
imp 25056 89
imp 25057 89
imp 622 25058
imp 25059 89
imp 25053 25060
imp 25061 89
imp 25052 25062
imp 25063 89
imp 18726 25064
imp 575 25065
all 25066
all 25067
imp 25044 89
imp 25068 25069
imp 25070 89
imp 25071 89
imp 25044 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
spec 648 0 2679
* 51 0
s 25079
= 298 25080
imp 25081 89
all 25082
imp 25083 89
* 1 25080
+ 25085 0
= 0 25086
imp 25087 89
all 25088
imp 25089 89
imp 25090 89
imp 25084 25091
imp 25092 89
* 183 0
s 25094
= 7 25095
imp 25096 89
all 25097
imp 25098 89
* 1 25095
+ 25100 5
= 0 25101
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
imp 25099 25106
imp 25107 89
* 601 0
s 25109
= 600 25110
imp 25111 89
all 25112
imp 25113 89
* 1 25110
+ 25115 6
= 0 25116
imp 25117 89
all 25118
imp 25119 89
imp 25120 89
imp 25114 25121
imp 25122 89
imp 1163 25123
= 7 25110
imp 25125 89
all 25126
imp 25127 89
+ 25115 5
= 0 25129
imp 25130 89
all 25131
imp 25132 89
imp 25133 89
imp 25128 25134
imp 25135 89
imp 1164 25136
imp 25137 89
imp 25124 25138
imp 25139 89
imp 25108 25140
imp 575 25141
all 25142
all 25143
imp 25093 89
imp 25144 25145
imp 25146 89
imp 25147 89
imp 25093 25148
imp 25149 89
spec 25075 0 2679
+ 51 0
= 25152 25080
spec 25082 0 2679
= 25152 1
= 1 25080
= 25080 208
mul0 51
law 25158
refl 25080
law 25160
subst 25157 25079 0 25159 25161
subst 25156 25080 51 25162 25161
add0 51
law 25164
subst 25155 51 25080 25163 25165
mp 25153 25154 25166
intro 25167
mp 25084 2679 25168
* 0 25080
+ 25170 0
= 0 25171
spec 25088 0 2679
= 1 25171
= 25171 1
+ 0 0
add0 0
law 25177
= 25171 6454
= 25170 1
* 0 51
spec 49 51 2679
= 25170 48
refl 25170
law 25184
subst 25183 25080 51 25162 25185
subst 25180 25181 0 25182 25186
refl 25171
law 25188
subst 25179 25170 0 25187 25189
subst 25175 25176 0 25178 25190
subst 25174 25171 0 25191 25189
mp 25172 25173 25192
intro 25193
mp 25090 25169 25194
intro 25195
mp 25093 2679 25196
mp 25144 2679 18754
mp 25093 25198 25196
intro 25199
mp 25147 25197 25200
intro 25201
mp 25150 25151 25202
intro 25203
mp 25077 25078 25204
intro 25205
gen 25206
mp 651 25037 25207
intro 25208
+ 558 1
= 25210 69
imp 25211 89
all 25212
imp 25213 89
= 7 558
imp 25215 89
all 25216
imp 25217 89
= 184 16163
imp 25219 89
all 25220
imp 25221 89
+ 16163 1
= 25223 5
imp 25224 89
all 25225
imp 25226 89
imp 25227 201
imp 25222 25228
s 55
spec 2709 25230 2710
spec 25229 59 25231
= 208 25230
spec 8766 25230 8767
= 1 558
= 558 1
= 558 208
refl 25230
law 25238
subst 25237 55 1 21203 25239
subst 25236 208 6449 6467 25240
subst 25236 6449 298 6451 25241
subst 25235 25230 298 25242 25239
subst 6448 298 25230 25243 6468
mp 25233 25234 25244
mp 25218 25232 25245
= 1457 69
imp 25247 89
all 25248
imp 25249 89
= 25223 739
imp 25251 89
all 25252
imp 25253 89
= 1655 5
imp 25255 89
all 25256
imp 25257 89
imp 25258 25227
imp 25254 25259
+ 16650 1
= 25261 17
imp 25262 89
all 25263
imp 25264 89
= 25261 5
imp 25266 89
all 25267
imp 25268 89
imp 123 25269
imp 25265 25270
all 25271
spec 140 25230 2679
spec 25272 59 25273
spec 25260 59 25274
= 25223 163
imp 25276 89
all 25277
imp 25278 89
imp 123 25279
imp 443 25280
imp 1903 25281
= 25223 1590
imp 25283 89
all 25284
imp 25285 89
imp 123 25286
imp 443 25287
imp 2501 25288
all 25289
all 25282
all 25291
spec 455 51 2679
spec 25292 5 25293
spec 25290 1 25294
spec 25282 1 25295
mp 428 2679 2679
intro 25297
intro 25298
mp 520 2679 25299
intro 25300
dne 25301
mp 428 25296 25302
mp 302 25303 13619
mp 107 25304 22167
mp 25214 25275 25305
= 59 59
= 69 1
imp 25308 25258
spec 125 59 2679
spec 25309 59 25310
mp 25307 25311 4687
mp 25250 25306 25312
mp 25214 25246 25313
intro 25314
intro 25315
gen 25316
gen 25317
mp 556 25209 25318
intro 25319
imp 317 547
all 25321
all 25322
imp 2677 547
spec 25322 208 2679
spec 25324 1 25325
mp 2673 25326 2682
gen 25327
intro 25328
all 25324
imp 25322 25330
all 25331
imp 2692 547
all 25333
ind 25322
mp 25334 25335 2720
spec 328 1 2679
imp 11020 254
imp 302 25338
spec 225 51 2679
spec 25339 1 25340
mp 302 25341 13619
refl 51
law 25343
subst 259 51 1 2679 25344
mp 259 2679 25345
intro 25346
mp 11020 25342 25347
mp 254 25337 25348
mp 268 25349 2679
imp 267 511
imp 25351 89
imp 25352 89
all 25353
imp 25354 89
imp 806 547
spec 25356 1 2679
mp 317 25357 2679
spec 11021 1 11022
mp 254 25359 2679
mp 11019 25360 4729
intro 25361
mp 260 25358 25362
imp 880 89
imp 267 25364
imp 25365 89
imp 25366 89
all 25367
imp 25368 89
spec 25367 1 2679
imp 338 291
imp 11630 25371
spec 341 5 15633
spec 25372 17 25373
mp 258 25374 2679
mp 11630 25375 2679
mp 510 4710 25376
intro 25377
mp 25352 25370 25378
intro 25379
intro 25380
mp 258 25381 4707
intro 25382
mp 267 25383 4715
intro 25384
mp 543 25385 2679
mp 25369 2679 25386
intro 25387
gen 25388
mp 545 25363 25389
intro 25390
dne 25391
intro 25392
mp 317 2679 2679
intro 25394
intro 25395
mp 319 2679 25396
intro 25397
dne 25398
mp 317 25393 25399
intro 25400
mp 254 2679 2679
intro 25402
intro 25403
mp 319 2679 25404
intro 25405
dne 25406
mp 254 25401 25407
intro 25408
mp 320 2679 2679
intro 25410
intro 25411
mp 322 2679 25412
intro 25413
dne 25414
mp 320 25409 25415
intro 25416
mp 322 2679 4704
intro 25418
dne 25419
mp 258 25417 25420
intro 25421
mp 323 25422 2679
mp 25355 2679 25423
intro 25424
gen 25425
mp 325 25350 25426
intro 25427
dne 25428
mp 546 2679 25429
intro 25430
imp 92 89
imp 267 25432
imp 25433 89
spec 544 1 2679
mp 92 4710 15603
intro 25436
mp 25434 25435 25437
intro 25438
mp 546 2679 25439
intro 25440
mp 268 25431 25441
intro 25442
dne 25443
mp 546 2679 25444
intro 25445
* 249 1
= 25447 5
imp 25448 89
all 25449
imp 25450 89
imp 25451 89
imp 541 25452
imp 25453 89
spec 544 249 2679
mp 541 2679 2679
spec 102 249 2679
subst 25451 0 1 4895 25457
mp 25451 25456 25458
intro 25459
mp 25454 25455 25460
intro 25461
mp 546 2679 25462
intro 25463
mp 207 25446 25464
intro 25465
dne 25466
intro 25467
intro 25468
imp 1654 547
spec 25470 1 2679
mp 806 25471 4929
intro 25472
gen 25473
mp 25322 25469 25474
intro 25475
gen 25476
intro 25477
gen 25478
mp 25332 25336 25479
mp 25323 25329 25480
mp 548 25320 25481
intro 25482
= 8 51
imp 25484 89
all 25485
imp 25486 89
imp 534 89
imp 25487 25488
imp 254 25489
all 25490
s 249
+ 25492 1
* 249 249
= 25493 25494
imp 25495 89
all 25496
imp 25497 89
= 25493 368
imp 25499 89
all 25500
imp 25501 89
imp 219 25488
imp 254 25503
all 25504
imp 25505 541
imp 25502 25506
imp 530 25507
spec 525 249 2679
spec 25508 51 25509
+ 249 0
= 25511 249
spec 528 0 2679
= 25511 1
+ 51 51
= 1 25515
= 25515 1
s 25152
= 25518 208
refl 25518
law 25520
subst 25519 25152 51 25165 25521
addS 51 0
law 25523
subst 25517 25518 249 25522 25524
refl 25515
law 25526
subst 25516 25515 249 25525 25527
refl 249
law 25529
subst 535 249 25515 25528 25530
+ 25515 0
add0 25515
law 25533
= 25511 6454
refl 25511
law 25536
subst 25535 249 25515 25528 25537
subst 25514 25532 25515 25534 25538
subst 25514 25515 249 25531 25539
mp 25512 25513 25540
intro 25541
mp 530 25510 25542
+ 25492 51
= 25544 25494
spec 25496 51 2679
= 25544 1
+ 51 25515
+ 51 25548
= 1 25494
= 25494 1
* 25515 25515
= 25552 1
+ 25515 25515
+ 25515 1
= 25555 9286
spec 8272 51 8273
spec 25556 25515 25557
* 51 25515
+ 25559 25559
= 25560 1
+ 25515 25559
= 25562 25555
= 25559 1
+ 350 350
= 25565 1
+ 51 350
= 25567 298
refl 25567
law 25569
subst 25568 350 51 8320 25570
+ 1 350
= 25565 25572
refl 25565
law 25574
subst 25573 350 51 8320 25575
subst 25566 25567 25515 25571 25576
spec 8327 51 8333
subst 25564 25565 25515 25577 25578
refl 25562
law 25580
subst 25563 25559 25515 25579 25581
+ 1 25559
= 25560 25583
refl 25560
law 25585
subst 25584 25559 25515 25579 25586
subst 25561 25562 25554 25582 25587
* 25515 1
+ 55 55
= 25589 25590
spec 5712 51 5713
spec 25591 25515 25592
subst 25553 25560 25554 25588 25593
subst 25553 25554 25549 25558 25594
* 25515 249
= 25596 25589
refl 25596
law 25598
subst 25597 249 25515 25528 25599
* 1 249
= 25494 25601
refl 25494
law 25603
subst 25602 249 25515 25528 25604
subst 25551 25596 25552 25600 25605
subst 25551 25552 25549 25595 25606
subst 25550 25494 25549 25607 25604
+ 25548 51
= 25609 1
+ 25515 51
+ 51 25611
= 25612 298
spec 25556 51 25557
refl 25612
law 25615
subst 25613 25611 25548 25614 25616
+ 25548 1
+ 51 25555
= 25618 25619
spec 8272 25515 8273
spec 25620 51 25621
subst 25610 25612 25549 25617 25622
= 25544 6449
= 25492 1
s 25515
= 1 25611
= 25611 1
s 25532
= 25629 208
refl 25629
law 25631
subst 25630 25532 25515 25534 25632
addS 25515 0
law 25634
subst 25628 25629 25626 25633 25635
refl 25611
law 25637
subst 25627 25611 25626 25636 25638
= 25492 208
refl 25492
law 25641
subst 25640 249 25515 25528 25642
subst 25625 25626 25611 25639 25643
subst 25625 25611 25548 25614 25644
refl 25544
law 25646
subst 25624 25492 25548 25645 25647
subst 25547 25609 25549 25623 25648
subst 25547 25549 25494 25608 25649
mp 25545 25546 25650
intro 25651
mp 25498 25543 25652
= 250 51
imp 25654 89
all 25655
imp 25656 89
spec 196 51 2679
imp 123 254
imp 428 25659
all 25660
spec 140 249 2679
spec 25661 1 25662
spec 25660 51 25663
mp 254 25664 2679
mp 25487 25665 2679
mp 25657 25658 25666
intro 25667
intro 25668
intro 25669
gen 25670
mp 25491 25653 25671
mp 541 25483 25672
intro 25673
= 374 142
imp 25675 89
all 25676
imp 25677 89
= 435 368
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
imp 25678 25683
imp 25684 89
imp 25685 123
all 25686
imp 25687 511
imp 254 25688
all 25689
imp 25690 89
imp 428 25691
imp 25692 89
imp 521 25693
imp 25693 521
imp 25695 89
imp 25694 25696
spec 505 5 2679
mp 25695 2679 2679
intro 25699
intro 25700
mp 25697 25698 25701
intro 25702
dne 25703
imp 676 25364
imp 254 25705
spec 25706 1 2679
mp 254 25707 2679
imp 2706 89
imp 25709 676
spec 363 5 2679
spec 25710 1 25711
imp 25685 89
all 25713
spec 416 17 2679
= 435 142
imp 25716 89
all 25717
imp 25718 89
spec 196 127 2679
* 394 394
+ 25721 1
= 25722 142
imp 25723 89
all 25724
imp 25725 89
= 435 25721
imp 25727 89
all 25728
imp 25729 89
* 434 434
= 2970 25731
imp 25732 89
all 25733
imp 25734 89
+ 25731 1
= 25736 5
imp 25737 89
all 25738
imp 25739 89
imp 25740 13577
imp 25735 25741
= 3572 17
imp 25743 89
all 25744
imp 25745 89
= 3572 5
imp 25747 89
all 25748
imp 25749 89
imp 123 25750
imp 25746 25751
all 25752
* 183 183
spec 140 394 2679
spec 25753 25754 25755
spec 25742 127 25756
mp 25730 25757 2679
= 25722 365
imp 25759 89
all 25760
imp 25761 89
= 25736 470
imp 25763 89
all 25764
imp 25765 89
= 471 5
imp 25767 89
all 25768
imp 25769 89
imp 25770 25740
imp 25766 25771
* 940 940
+ 25773 1
= 25774 17
imp 25775 89
all 25776
imp 25777 89
= 25774 5
imp 25779 89
all 25780
imp 25781 89
imp 123 25782
imp 25778 25783
all 25784
spec 140 25754 2679
spec 25785 23730 25786
spec 25772 127 25787
= 25736 69
imp 25789 89
all 25790
imp 25791 89
imp 13349 25792
imp 16321 25793
= 2970 127
imp 25795 89
all 25796
imp 25797 89
= 19846 163
imp 25799 89
all 25800
imp 25801 89
imp 123 25802
imp 25798 25803
all 25804
= 3572 127
imp 25806 89
all 25807
imp 25808 89
= 19915 163
imp 25810 89
all 25811
imp 25812 89
imp 123 25813
imp 25809 25814
all 25815
all 25816
spec 172 183 2679
spec 25817 1 25818
spec 25805 183 25819
spec 25794 1 25820
imp 136 13349
imp 439 25822
= 2970 17
imp 25824 89
all 25825
imp 25826 89
imp 123 13577
imp 25827 25828
all 25829
spec 140 183 2679
spec 25830 5 25831
spec 25823 1 25832
mp 2702 25833 2679
= 374 755
imp 25835 89
all 25836
imp 25837 89
= 2970 368
imp 25839 89
all 25840
imp 25841 89
imp 25842 89
imp 25838 25843
imp 25844 89
imp 25845 136
spec 25846 1 2679
mp 25685 25847 2679
mp 123 25834 25848
mp 2706 25821 25849
mp 2706 25850 25849
mp 25762 25788 25851
mp 25678 2679 2679
intro 25853
intro 25854
mp 25684 2679 25855
intro 25856
dne 25857
mp 25678 25852 25858
mp 25726 25758 25859
mp 25719 25720 25860
mp 89 2679 25861
intro 25862
gen 25863
mp 25714 25715 25864
intro 25865
dne 25866
intro 25867
mp 361 25712 25868
mp 219 25708 25869
mp 510 25870 2679
intro 25871
intro 25872
intro 25873
gen 25874
mp 25690 25297 25875
intro 25876
mp 25693 25704 25877
intro 25878
intro 25879
intro 25880
gen 25881
gen 25882
mp 526 25674 25883
intro 25884
mp 266 2679 25404
intro 25886
dne 25887
mp 254 2679 25888
imp 487 89
all 25890
spec 416 5 2679
imp 2706 268
imp 1903 25893
imp 338 25894
spec 432 5 2679
spec 25895 17 25896
mp 11630 25897 2679
mp 428 25898 2679
imp 201 2706
imp 13405 25900
spec 16324 208 16325
spec 25901 17 25902
spec 20174 1 20175
imp 25685 136
spec 25905 1 2679
mp 487 25906 2679
mp 123 25904 25907
mp 188 25903 25908
imp 25685 1654
spec 468 17 2679
mp 1903 25911 8114
spec 25910 1 25912
mp 487 25913 2679
mp 806 25909 25914
mp 1116 25899 25915
mp 1909 25916 2679
mp 89 2679 25917
intro 25918
gen 25919
mp 25891 25892 25920
intro 25921
dne 25922
intro 25923
intro 25924
intro 25925
gen 25926
mp 497 25889 25927
intro 25928
intro 25929
mp 501 2679 25930
mp 254 25337 2679
mp 268 25932 2679
imp 25845 123
all 25934
imp 25935 25364
imp 254 25936
spec 25937 1 2679
mp 1903 8108 2679
mp 876 8106 25939
mp 8105 25940 8119
intro 25941
mp 1790 4692 25942
mp 206 25943 13616
intro 25944
mp 2901 13615 25945
mp 302 25341 25946
imp 2706 1703
spec 204 5 2679
spec 25948 17 25949
mp 1116 25950 2679
subst 12429 51 1 4729 20726
subst 4685 59 5 25952 4687
subst 1702 59 17 2679 25953
mp 1740 25951 25954
intro 25955
mp 259 25956 25345
intro 25957
mp 11020 25947 25958
mp 254 25938 25959
= 471 142
imp 25961 89
all 25962
imp 25963 89
+ 21272 1
= 25965 755
imp 25966 89
all 25967
imp 25968 89
imp 25969 25846
= 471 591
imp 25971 89
all 25972
imp 25973 89
= 374 591
imp 25975 89
all 25976
imp 25977 89
= 3572 368
imp 25979 89
all 25980
imp 25981 89
imp 25982 89
imp 25978 25983
imp 25984 89
imp 25985 123
imp 25974 25986
all 25987
spec 491 127 2679
spec 25988 5 25989
spec 25970 1 25990
all 1657
imp 25992 89
= 471 739
imp 25994 89
all 25995
imp 25996 89
= 25965 1686
imp 25998 89
all 25999
imp 26000 89
= 13038 5
imp 26002 89
all 26003
imp 26004 89
= 25965 5
imp 26006 89
all 26007
imp 26008 89
imp 26005 26009
imp 26001 26010
+ 21293 1
= 26012 17
imp 26013 89
all 26014
imp 26015 89
= 26012 5
imp 26017 89
all 26018
imp 26019 89
imp 123 26020
imp 26016 26021
all 26022
spec 140 365 2679
spec 26023 69 26024
spec 26011 127 26025
= 25965 1590
imp 26027 89
all 26028
imp 26029 89
imp 136 26030
imp 23018 26031
= 143 755
imp 26033 89
all 26034
imp 26035 89
= 162 1557
imp 26037 89
all 26038
imp 26039 89
imp 123 26040
imp 26036 26041
all 26042
= 12943 163
imp 26044 89
all 26045
imp 26046 89
imp 123 26047
imp 13392 26048
all 26049
all 26050
spec 172 5 2679
spec 26051 17 26052
spec 26043 5 26053
spec 26032 5 26054
imp 132 89
imp 24820 754
spec 221 17 2679
spec 26057 5 26058
mp 26056 26059 2679
mp 766 26055 26060
mp 12371 26061 12397
mp 25997 26026 26062
= 69 127
imp 13089 26005
spec 125 69 2679
spec 26065 127 26066
mp 26064 26067 2679
mp 25993 26063 26068
mp 25964 25991 26069
mp 25685 26070 2679
intro 26071
gen 26072
mp 25687 25960 26073
mp 510 26074 4691
mp 89 2679 26075
intro 26076
all 25905
spec 25937 5 2679
mp 428 26079 2679
= 25965 142
imp 26081 89
all 26082
imp 26083 89
= 26012 755
imp 26085 89
all 26086
imp 26087 89
imp 25845 1012
imp 26088 26089
spec 25988 17 25989
spec 26090 1 26091
= 25965 739
imp 26093 89
all 26094
imp 26095 89
= 26012 1686
imp 26097 89
all 26098
imp 26099 89
imp 26005 26020
imp 26100 26101
+ 21362 1
= 26103 17
imp 26104 89
all 26105
imp 26106 89
= 26103 5
imp 26108 89
all 26109
imp 26110 89
imp 123 26111
imp 26107 26112
all 26113
spec 140 470 2679
spec 26114 69 26115
spec 26102 127 26116
= 26012 1590
imp 26118 89
all 26119
imp 26120 89
imp 1012 26121
imp 20237 26122
= 12943 1557
imp 26124 89
all 26125
imp 26126 89
imp 123 26127
imp 15226 26128
all 26129
= 7272 127
imp 26131 89
all 26132
imp 26133 89
= 15168 163
imp 26135 89
all 26136
imp 26137 89
imp 123 26138
imp 26134 26139
all 26140
all 26141
spec 172 17 2679
spec 26142 17 26143
spec 26130 17 26144
spec 26123 5 26145
mp 12375 26146 22275
mp 132 26147 2679
mp 26096 26117 26148
mp 25993 26149 26068
mp 26084 26092 26150
mp 25685 26151 2679
intro 26152
gen 26153
mp 26078 26080 26154
mp 11630 26155 2679
mp 89 2679 26156
intro 26157
mp 215 26077 26158
intro 26159
dne 26160
mp 89 2679 26161
intro 26162
gen 26163
mp 257 2679 26164
intro 26165
dne 26166
intro 26167
mp 317 26168 25399
intro 26169
mp 254 26170 25407
intro 26171
mp 320 26172 25415
intro 26173
mp 258 26174 25420
intro 26175
mp 323 26176 2679
mp 89 2679 26177
intro 26178
gen 26179
mp 325 25933 26180
intro 26181
dne 26182
intro 26183
dne 26184
intro 26185
mp 497 2679 2679
intro 26187
intro 26188
mp 499 2679 26189
intro 26190
dne 26191
mp 497 26186 26192
intro 26193
mp 499 2679 25404
intro 26195
dne 26196
mp 254 26194 26197
intro 26198
mp 500 26199 2679
intro 26200
mp 502 25931 26201
intro 26202
gen 26203
mp 506 25885 26204
intro 26205
spec 363 1 2679
spec 362 5 26207
= 480 127
imp 26209 89
all 26210
imp 26211 89
spec 196 17 2679
+ 368 1
= 26214 127
imp 26215 89
all 26216
imp 26217 89
= 435 25754
imp 26219 89
all 26220
imp 26221 89
+ 25754 1
= 26223 5
imp 26224 89
all 26225
imp 26226 89
imp 26227 13349
imp 26222 26228
spec 25830 23746 25831
spec 26229 17 26230
mp 484 2679 2679
intro 26232
intro 26233
mp 486 2679 26234
intro 26235
dne 26236
mp 484 26231 26237
= 26214 470
imp 26239 89
all 26240
imp 26241 89
= 26223 21272
imp 26243 89
all 26244
imp 26245 89
imp 26009 26227
imp 26246 26247
= 25722 17
imp 26249 89
all 26250
imp 26251 89
= 25722 5
imp 26253 89
all 26254
imp 26255 89
imp 123 26256
imp 26252 26257
all 26258
spec 140 23746 2679
spec 26259 365 26260
spec 26248 17 26261
= 26223 163
imp 26263 89
all 26264
imp 26265 89
imp 201 26266
imp 1116 26267
+ 23240 1
= 26269 1590
imp 26270 89
all 26271
imp 26272 89
imp 123 26273
imp 18179 26274
all 26275
+ 23085 1
= 26277 163
imp 26278 89
all 26279
imp 26280 89
imp 123 26281
imp 439 26282
all 26283
all 26284
spec 172 208 2679
spec 26285 5 26286
spec 26276 208 26287
spec 26268 5 26288
mp 317 26289 2679
mp 317 26290 2679
mp 26242 26262 26291
mp 475 26292 2679
mp 26218 26238 26293
mp 26212 26213 26294
intro 26295
mp 318 26208 26296
intro 26297
intro 26298
gen 26299
gen 26300
gen 26301
mp 492 26206 26302
intro 26303
imp 487 806
imp 1903 26305
spec 465 5 2679
spec 26306 1 26307
mp 428 26308 2679
mp 393 26309 2679
intro 26310
gen 26311
intro 26312
gen 26313
mp 469 26304 26314
intro 26315
imp 680 806
spec 359 5 2679
spec 26317 1 26318
= 471 17
imp 26320 89
all 26321
imp 26322 89
= 184 470
imp 26324 89
all 26325
imp 26326 89
= 480 21272
imp 26328 89
all 26329
imp 26330 89
imp 26009 2706
imp 26331 26332
spec 16324 365 16325
spec 26333 5 26334
spec 461 5 2679
mp 428 26336 2679
mp 26327 26335 26337
= 471 365
imp 26339 89
all 26340
imp 26341 89
= 25965 470
imp 26343 89
all 26344
imp 26345 89
imp 25770 26009
imp 26346 26347
spec 26023 23730 26024
spec 26348 5 26349
= 25965 69
imp 26351 89
all 26352
imp 26353 89
imp 136 26354
imp 132 26355
spec 26051 1 26052
spec 170 5 26357
spec 26356 1 26358
mp 123 26359 2679
mp 123 26360 2679
mp 26342 26350 26361
mp 386 2679 2679
intro 26363
intro 26364
mp 392 2679 26365
intro 26366
dne 26367
mp 386 26362 26368
mp 26323 26338 26369
mp 18735 18736 26370
intro 26371
mp 215 26319 26372
intro 26373
intro 26374
gen 26375
gen 26376
mp 466 26316 26377
intro 26378
= 25210 365
imp 26380 89
all 26381
imp 26382 89
spec 25229 23730 25231
mp 25218 26384 25245
= 25223 470
imp 26386 89
all 26387
imp 26388 89
imp 25770 25227
imp 26389 26390
spec 25272 23730 25273
spec 26391 23730 26392
= 25223 69
imp 26394 89
all 26395
imp 26396 89
imp 123 26397
imp 443 26398
imp 428 26399
spec 25292 1 25293
spec 25291 1 26401
spec 26400 1 26402
mp 254 26403 2679
spec 2914 1 2919
mp 2912 26405 2921
mp 254 26406 2679
mp 302 26404 26407
mp 107 26408 22167
mp 26383 26393 26409
= 23730 23730
= 365 1
imp 26412 25770
spec 125 23730 2679
spec 26413 23730 26414
refl 23730
law 26416
mp 26411 26415 26417
mp 378 26410 26418
mp 26383 26385 26419
intro 26420
gen 26421
mp 462 26379 26422
intro 26423
= 445 23085
imp 26425 89
all 26426
imp 26427 89
s 4438
+ 26429 1
= 26430 18364
imp 26431 89
all 26432
imp 26433 89
+ 18364 1
= 26435 5
imp 26436 89
all 26437
imp 26438 89
= 26430 5
imp 26440 89
all 26441
imp 26442 89
imp 26439 26443
imp 26434 26444
= 5822 17
imp 26446 89
all 26447
imp 26448 89
= 5822 5
imp 26450 89
all 26451
imp 26452 89
imp 123 26453
imp 26449 26454
all 26455
spec 140 8962 2679
spec 26456 3573 26457
spec 26445 70 26458
+ 161 51
+ 26460 1
= 26461 23085
imp 26462 89
all 26463
imp 26464 89
= 445 26460
imp 26466 89
all 26467
imp 26468 89
+ 4438 51
= 26430 26470
imp 26471 89
all 26472
imp 26473 89
+ 26470 1
= 26475 5
imp 26476 89
all 26477
imp 26478 89
imp 26479 26443
imp 26474 26480
spec 26456 8965 26457
spec 26481 3573 26482
= 8962 8965
= 444 1
imp 26485 26443
spec 125 8962 2679
spec 26486 8965 26487
= 1 26460
= 26460 1
= 26460 6449
refl 8965
law 26492
subst 26491 163 6425 9373 26493
subst 26490 8983 9391 9398 26494
subst 26489 8965 9391 26495 26493
s 6425
= 1 9395
= 9395 1
+ 1818 0
s 26500
= 26501 208
add0 6425
law 26503
refl 8989
law 26505
subst 26502 8988 6425 26504 26506
addS 6425 0
law 26508
subst 26499 8989 26497 26507 26509
refl 8983
law 26511
subst 26498 8983 26497 26510 26512
= 444 208
refl 8962
law 26515
subst 26514 163 6425 9373 26516
subst 26485 26497 8983 26513 26517
subst 26485 8983 9391 9398 26518
subst 26485 9391 8965 26496 26519
mp 26484 26488 26520
mp 26469 26483 26521
+ 161 17
+ 26523 1
= 26524 23085
imp 26525 89
all 26526
imp 26527 89
= 26461 26523
imp 26529 89
all 26530
imp 26531 89
+ 4438 127
= 26475 26533
imp 26534 89
all 26535
imp 26536 89
+ 26533 1
= 26538 5
imp 26539 89
all 26540
imp 26541 89
imp 26542 26479
imp 26537 26543
+ 3634 51
+ 26545 1
= 26546 17
imp 26547 89
all 26548
imp 26549 89
= 26546 5
imp 26551 89
all 26552
imp 26553 89
imp 123 26554
imp 26550 26555
all 26556
+ 163 5
spec 140 8965 2679
spec 26557 26558 26559
spec 26544 3573 26560
= 162 161
imp 26562 89
all 26563
imp 26564 89
+ 4438 1
= 26566 4438
imp 26567 89
all 26568
imp 26569 89
+ 4438 5
= 26475 26571
imp 26572 89
all 26573
imp 26574 89
imp 302 26575
imp 26570 26576
+ 3634 1
= 26578 3634
imp 26579 89
all 26580
imp 26581 89
+ 3634 17
+ 26583 1
= 26584 9796
imp 26585 89
all 26586
imp 26587 89
imp 123 26588
imp 26582 26589
all 26590
+ 1934 1
= 26592 127
imp 26593 89
all 26594
imp 26595 89
+ 1934 17
+ 26597 1
= 26598 150
imp 26599 89
all 26600
imp 26601 89
imp 123 26602
imp 26596 26603
all 26604
all 26605
spec 159 163 2679
spec 26606 163 26607
spec 26591 51 26608
spec 26577 5 26609
spec 107 163 2679
mp 26565 26610 26611
mp 443 26612 2679
mp 26532 26561 26613
= 26558 3573
= 26523 1
imp 26616 26542
spec 125 26558 2679
spec 26617 3573 26618
= 1 23085
subst 26620 3573 23394 23538 23536
+ 6425 5
spec 9303 5 9304
= 26523 42
refl 26558
law 26625
subst 26624 163 6425 9373 26626
subst 26616 26622 23394 26623 26627
subst 26616 23394 3573 26621 26628
mp 26615 26619 26629
mp 26528 26614 26630
mp 26465 26522 26631
mp 26428 26459 26632
= 2970 142
imp 26634 89
all 26635
imp 26636 89
= 26435 1590
imp 26638 89
all 26639
imp 26640 89
imp 136 26641
imp 26637 26642
= 3572 755
imp 26644 89
all 26645
imp 26646 89
= 19915 1557
imp 26648 89
all 26649
imp 26650 89
imp 123 26651
imp 26647 26652
all 26653
= 3804 127
imp 26655 89
all 26656
imp 26657 89
= 19987 163
imp 26659 89
all 26660
imp 26661 89
imp 123 26662
imp 26658 26663
all 26664
all 26665
spec 172 394 2679
spec 26666 17 26667
spec 26654 5 26668
spec 26643 1 26669
mp 439 26670 2679
mp 123 26671 2679
mp 26281 26633 26672
intro 26673
intro 26674
intro 26675
gen 26676
gen 26677
gen 26678
gen 26679
mp 456 26424 26680
intro 26681
= 17 51
imp 26683 89
imp 1703 268
imp 26684 26685
imp 338 26686
spec 423 5 2679
spec 26687 1 26688
mp 291 26689 2679
= 51 5
spec 11021 5 11022
mp 428 26692 2679
subst 515 5 51 2679 5395
mp 26691 26693 26694
intro 26695
mp 419 26690 26696
spec 25948 1 25949
mp 201 26698 2679
mp 202 26697 26699
intro 26700
intro 26701
intro 26702
gen 26703
gen 26704
mp 433 26682 26705
intro 26706
mp 264 2679 2679
intro 26708
intro 26709
mp 266 2679 26710
intro 26711
dne 26712
spec 263 5 26713
mp 291 26714 2679
mp 419 26715 2679
mp 119 2679 26716
intro 26717
intro 26718
intro 26719
intro 26720
gen 26721
gen 26722
mp 424 26707 26723
intro 26724
= 374 183
imp 26726 89
all 26727
imp 26728 89
= 9730 368
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
imp 26729 26734
imp 26735 89
imp 26736 89
all 26737
imp 26738 89
imp 416 26739
all 26740
= 374 0
imp 26742 89
all 26743
imp 26744 89
= 298 368
imp 26746 89
all 26747
imp 26748 89
imp 26749 89
imp 26745 26750
imp 26751 89
imp 26752 89
all 26753
imp 26754 89
ind 416
spec 26753 0 2679
mp 357 26757 2679
intro 26758
mp 26755 26756 26759
= 374 434
imp 26761 89
all 26762
imp 26763 89
= 9758 368
imp 26765 89
all 26766
imp 26767 89
imp 26768 89
imp 26764 26769
imp 26770 89
imp 26771 89
all 26772
imp 26773 89
imp 487 26774
spec 412 5 2679
spec 26775 1 26776
mp 393 26777 2679
mp 410 2679 26778
intro 26779
gen 26780
mp 415 2679 26781
intro 26782
dne 26783
intro 26784
gen 26785
mp 26741 26760 26786
mp 417 26725 26787
intro 26788
= 26214 183
imp 26790 89
all 26791
imp 26792 89
* 599 599
= 9730 26794
imp 26795 89
all 26796
imp 26797 89
imp 26798 89
imp 26793 26799
imp 26800 89
spec 408 208 2679
* 601 601
= 7 26803
imp 26804 89
all 26805
imp 26806 89
imp 26807 89
imp 26227 26808
imp 26809 89
= 8 25754
imp 26811 89
all 26812
imp 26813 89
imp 26814 24115
imp 26227 26815
spec 229 23746 2679
spec 26816 6 26817
imp 9755 89
imp 26819 24750
spec 363 6 2679
spec 26820 23746 26821
mp 26734 26822 2679
mp 26793 26818 26823
mp 390 2679 2679
intro 26825
intro 26826
mp 392 2679 26827
intro 26828
dne 26829
mp 390 26824 26830
spec 381 208 2679
subst 26810 23746 6 26831 26832
mp 26801 26802 26833
intro 26834
mp 410 2679 26835
intro 26836
spec 408 1 2679
imp 136 25770
imp 475 26839
= 25965 17
imp 26841 89
all 26842
imp 26843 89
imp 123 26009
imp 26844 26845
all 26846
spec 140 23730 2679
spec 26847 5 26848
spec 26840 6 26849
mp 386 26850 26368
spec 117 5 2679
mp 19325 26851 26852
mp 26729 2679 26853
mp 26733 26854 2679
intro 26855
mp 26736 26838 26856
intro 26857
mp 410 2679 26858
intro 26859
mp 26734 26837 26860
intro 26861
dne 26862
intro 26863
gen 26864
gen 26865
mp 413 26789 26866
intro 26867
spec 107 23730 2679
mp 378 2679 26869
spec 372 1 2679
mp 372 26870 26871
intro 26872
gen 26873
mp 382 26868 26874
intro 26875
s 23730
+ 1 1
+ 26877 26878
= 26879 23746
spec 370 26878 2679
+ 5 5
+ 366 26882
= 26883 1
= 1 368
subst 26885 23746 23932 24178 24175
+ 24365 26878
+ 51 365
+ 26888 26882
= 26889 1
+ 23730 26878
+ 51 26891
+ 365 26882
+ 51 26893
= 26894 298
= 26893 1
+ 23730 1
+ 1 26897
+ 365 5
+ 5 26899
= 26900 8
spec 24373 1 24374
refl 26898
law 26903
subst 26901 26897 23930 26902 26904
spec 23963 1 23964
subst 26896 26898 23931 26905 26906
refl 26892
law 26908
subst 26895 26891 23931 26907 26909
+ 26888 1
= 26911 23799
spec 8272 23730 8273
spec 26912 26878 26913
subst 26890 26892 23932 26910 26914
+ 1 26882
= 26883 26916
= 366 1
= 1 24370
= 24370 1
+ 23730 0
s 26921
+ 365 0
s 26923
= 26924 208
add0 23730
law 26926
refl 26922
law 26928
subst 26925 26921 23730 26927 26929
addS 23730 0
law 26931
subst 26920 26922 26877 26930 26932
refl 24368
law 26934
subst 26919 24368 26877 26933 26935
subst 26918 24368 24365 24375 26936
refl 26879
law 26938
subst 26917 26877 24365 26937 26939
subst 26884 26887 23932 26915 26940
subst 26884 23932 23746 26886 26941
mp 26880 26881 26942
intro 26943
gen 26944
mp 373 26876 26945
intro 26946
mp 201 2679 20041
intro 26948
dne 26949
intro 26950
gen 26951
gen 26952
mp 364 26947 26953
intro 26954
spec 224 5 22394
mp 219 26956 15271
imp 1702 136
spec 125 5 2679
spec 26958 1 26959
subst 261 1 5 2679 4728
mp 119 26960 26961
mp 123 2679 26962
intro 26963
mp 269 26957 26964
intro 26965
gen 26966
gen 26967
mp 360 26955 26968
intro 26969
+ 344 0
= 26971 0
spec 347 0 2679
= 26971 1
= 26971 6454
mul0 0
law 26976
refl 26971
law 26978
subst 26975 344 0 26977 26979
subst 26974 25176 0 25178 26980
mp 26972 26973 26981
intro 26982
mp 349 2679 26983
= 25152 350
spec 352 0 2679
subst 25155 51 350 25007 25165
mp 26985 26986 26987
intro 26988
mp 354 26984 26989
intro 26990
mp 357 26970 26991
intro 26992
= 12301 17
spec 3733 59 2679
* 755 69
= 26996 1
* 7826 5
= 26998 1
= 26998 64
refl 12069
law 27001
subst 27000 1590 127 2679 27002
subst 26999 330 17 2679 27003
= 1 26998
* 755 70
= 12024 27006
spec 3630 5 3631
spec 27007 1 27008
subst 27005 12069 12301 27009 27002
subst 26997 12069 17 27004 27010
mp 26994 26995 27011
intro 27012
mp 3735 2679 27013
intro 27014
gen 27015
mp 333 2679 27016
intro 27017
dne 27018
mp 3731 2679 27019
intro 27020
gen 27021
mp 333 2679 27022
intro 27023
dne 27024
intro 27025
intro 27026
gen 27027
gen 27028
gen 27029
mp 343 26993 27030
intro 27031
spec 280 1 2679
mp 254 27033 2679
mp 268 27034 2679
imp 806 89
imp 254 27036
imp 27037 89
imp 27038 89
imp 510 27039
imp 27040 89
imp 27041 89
all 27042
imp 27043 89
spec 27042 1 2679
spec 295 5 4681
mp 258 27046 2679
= 0 5
spec 2902 5 2903
spec 2914 5 2919
mp 2912 27050 2921
mp 428 27051 2679
mp 443 27049 27052
mp 27048 27053 12133
intro 27054
mp 293 27047 27055
mp 206 27056 13616
intro 27057
mp 2901 13615 27058
mp 302 25341 27059
mp 11020 27060 25347
mp 254 2679 27061
spec 312 1 2679
spec 311 5 27063
mp 258 27064 2679
mp 293 27065 27055
mp 219 26956 27066
mp 269 27067 2679
mp 317 27062 27068
intro 27069
mp 320 4702 27070
intro 27071
mp 323 27045 27072
intro 27073
intro 27074
mp 269 2679 2679
intro 27076
intro 27077
mp 271 2679 27078
intro 27079
dne 27080
mp 269 27075 27081
intro 27082
mp 260 2679 2679
intro 27084
intro 27085
mp 271 2679 27086
intro 27087
dne 27088
mp 260 27083 27089
intro 27090
mp 272 2679 2679
intro 27092
intro 27093
mp 274 2679 27094
intro 27095
dne 27096
mp 272 27091 27097
intro 27098
mp 274 2679 4704
intro 27100
dne 27101
mp 258 27099 27102
intro 27103
mp 275 27104 2679
mp 27044 2679 27105
intro 27106
gen 27107
mp 277 27035 27108
intro 27109
dne 27110
intro 27111
intro 27112
gen 27113
mp 329 27032 27114
intro 27115
= 12841 17
imp 27117 89
all 27118
imp 27119 89
= 128 163
imp 27121 89
all 27122
imp 27123 89
= 143 161
imp 27125 89
all 27126
imp 27127 89
= 162 5
imp 27129 89
all 27130
imp 27131 89
imp 27132 1012
imp 27128 27133
spec 18508 70 18509
spec 27134 5 27135
= 143 1590
imp 27137 89
all 27138
imp 27139 89
imp 302 27140
spec 308 17 2679
spec 27141 1 27142
mp 302 27143 13619
mp 27124 27136 27144
imp 14088 27132
spec 125 70 2679
spec 27146 5 27147
mp 288 27148 2679
mp 27120 27145 27149
intro 27150
= 163 330
subst 27152 1 0 2679 11823
subst 14088 8050 0 12895 27153
subst 1702 70 0 27154 14101
mp 292 2679 27155
intro 27156
mp 207 27151 27157
mp 132 2679 27158
intro 27159
gen 27160
mp 290 2679 27161
intro 27162
dne 27163
intro 27164
intro 27165
gen 27166
gen 27167
mp 313 27116 27168
intro 27169
+ 11739 1
= 27171 69
imp 27172 89
all 27173
imp 27174 89
= 25 11739
imp 27176 89
all 27177
imp 27178 89
= 128 21463
imp 27180 89
all 27181
imp 27182 89
+ 21463 1
= 27184 5
imp 27185 89
all 27186
imp 27187 89
imp 27188 136
imp 27183 27189
spec 20189 8289 20190
spec 27190 59 27191
= 5 8289
spec 26958 8289 26959
= 1 11739
refl 8289
law 27196
subst 27195 8289 5 20726 27197
mp 27193 27194 27198
mp 27179 27192 27199
= 27184 163
imp 27201 89
all 27202
imp 27203 89
imp 302 27204
imp 12375 27205
= 162 1590
imp 27207 89
all 27208
imp 27209 89
imp 123 27210
imp 20237 27211
all 27212
spec 26051 5 26052
spec 27213 51 27214
spec 27206 1 27215
mp 12371 27216 12397
mp 302 27217 2679
mp 27175 27200 27218
intro 27219
gen 27220
gen 27221
mp 309 27170 27222
intro 27223
spec 286 1 2679
subst 258 5 0 2679 2679
mp 285 27225 27226
mp 206 2679 27227
intro 27228
intro 27229
intro 27230
gen 27231
gen 27232
mp 297 27224 27233
intro 27234
subst 6385 48 5 2679 6388
subst 1702 48 0 6386 27236
mp 292 2679 27237
intro 27238
gen 27239
mp 284 2679 27240
intro 27241
dne 27242
intro 27243
gen 27244
mp 287 27235 27245
intro 27246
imp 515 89
imp 27248 89
imp 260 27249
imp 27250 89
imp 27251 89
imp 510 27252
imp 27253 89
imp 27254 89
all 27255
imp 27256 89
spec 27255 1 2679
mp 269 27084 2679
intro 27259
mp 272 4702 27260
intro 27261
mp 275 27258 27262
intro 27263
mp 27257 2679 27264
intro 27265
dne 27266
intro 27267
intro 27268
gen 27269
mp 264 25402 27270
intro 27271
mp 267 2679 27272
intro 27273
dne 27274
intro 27275
intro 27276
gen 27277
mp 281 27247 27278
intro 27279
+ 5724 1
= 27281 5720
imp 27282 89
all 27283
imp 27284 89
= 7332 18
imp 27286 89
all 27287
imp 27288 89
imp 27289 20186
all 27290
spec 181 5 2679
spec 27291 1 27292
spec 179 51 27293
= 184 5720
imp 27295 89
all 27296
imp 27297 89
= 27281 183
imp 27299 89
all 27300
imp 27301 89
+ 7283 1
= 27303 394
imp 27304 89
all 27305
imp 27306 89
= 27303 5
imp 27308 89
all 27309
imp 27310 89
imp 2706 27311
imp 27307 27312
+ 7319 1
= 27314 17
imp 27315 89
all 27316
imp 27317 89
= 27314 5
imp 27319 89
all 27320
imp 27321 89
imp 123 27322
imp 27318 27323
all 27324
spec 140 5720 2679
spec 27325 6 27326
spec 27313 6449 27327
= 5720 6
imp 5726 27311
spec 125 5720 2679
spec 27330 6 27331
subst 5680 6 5688 5743 5682
subst 5726 5688 6 27333 5723
mp 27329 27332 27334
mp 27302 27328 27335
= 7 5720
imp 27337 89
all 27338
imp 27339 89
spec 25901 6449 25902
mp 188 27341 2679
= 208 6449
spec 8766 6449 8767
subst 6452 6449 298 6451 6466
subst 6448 298 6449 27345 6468
mp 27343 27344 27346
mp 27340 27342 27347
mp 27298 27336 27348
mp 27285 27294 27349
intro 27350
gen 27351
gen 27352
mp 248 27280 27353
intro 27354
= 236 235
= 235 12165
imp 27357 12547
imp 23018 27358
= 12165 236
imp 27360 1701
imp 20186 27361
all 27362
spec 241 5 2679
spec 27363 17 27364
spec 27359 1 27365
mp 766 27366 26060
= 1 8221
refl 235
law 27369
subst 27368 235 236 2679 27370
mp 27356 27367 27371
subst 515 5 17 27372 5395
mp 37 2679 27373
intro 27374
= 12165 235
imp 27376 15916
imp 147 27377
* 142 208
= 27379 236
imp 27380 13158
imp 15049 27381
all 27382
spec 241 17 2679
spec 27383 5 27384
spec 27378 1 27385
mp 132 27386 2679
mp 237 27387 2679
mp 37 2679 27388
intro 27389
mp 26056 27375 27390
intro 27391
dne 27392
intro 27393
gen 27394
gen 27395
gen 27396
mp 245 27355 27397
intro 27398
= 24172 0
= 142 143
= 1 20864
refl 6916
law 27403
subst 27402 6916 127 12892 27404
subst 27401 0 1 4895 27405
subst 15140 128 17 2679 27406
intro 27407
= 24694 0
= 8370 0
imp 27410 206
spec 233 64 2679
spec 27411 1 27412
+ 3103 5
= 27414 1
= 1 24829
mulS 1 5
law 27417
refl 24172
law 27419
subst 27416 24172 24694 27418 27420
subst 27415 24172 0 2679 27421
mp 27409 27413 27422
mp 206 27408 27423
intro 27424
+ 8221 24172
+ 8221 0
= 27426 27427
+ 1 24829
= 27429 6454
= 24829 0
imp 27430 27431
+ 1 24834
= 27433 13
= 24834 5
imp 27434 27435
all 27436
spec 46 24172 2679
spec 27437 0 27438
spec 27432 8221 27439
* 142 183
+ 27441 24829
= 27442 1
* 128 6
* 7331 183
= 27445 1
* 17 6
* 127 183
= 27448 1
+ 27441 0
= 1 27450
add0 8221
law 27452
refl 27427
law 27454
subst 27451 27427 8221 27453 27455
= 1 27441
refl 8221
law 27458
subst 27457 8221 27447 2679 27459
subst 27449 8221 27427 27456 27460
= 27445 8223
refl 27444
law 27463
subst 27462 128 17 2679 27464
subst 27446 27447 27427 27461 27465
+ 6425 127
+ 64 27467
+ 1 27468
= 1 27445
* 5694 5688
* 7598 5690
= 27472 1
+ 8239 27467
+ 8241 1
= 27475 8371
spec 22 64 7617
spec 27476 27467 27477
* 127 5688
+ 8278 27479
* 142 5690
+ 8281 27481
= 27482 1
+ 8239 27479
+ 8241 27481
= 27485 27475
= 27481 1
spec 7574 6425 7575
+ 21463 163
+ 11767 161
= 27490 1
+ 127 163
+ 142 161
= 27493 143
refl 27492
law 27495
subst 27494 163 6425 9373 27496
= 27490 23526
spec 53 127 2679
refl 27489
law 27500
subst 27498 21463 127 27499 27501
subst 27491 27492 6426 27497 27502
* 142 298
+ 11767 1592
= 27504 27505
spec 23317 51 23318
spec 27506 5 27507
subst 27487 27489 6426 27503 27508
subst 27487 6426 27467 27488 27509
refl 27484
law 27511
subst 27486 27479 27467 27510 27512
+ 1 27481
= 27482 27514
refl 27480
law 27516
subst 27515 8278 8239 8302 27517
subst 27483 27484 27474 27513 27518
* 7598 1
+ 59 1592
= 27520 27521
spec 79 127 20774
spec 27522 5688 27523
subst 27473 27480 27474 27519 27524
subst 27473 27474 27469 27478 27525
* 5694 6
* 7598 183
= 27528 27520
refl 27527
law 27530
subst 27529 6 5688 5743 27531
subst 27462 128 5694 7576 27464
subst 27446 27527 27471 27532 27533
subst 27446 27471 27469 27526 27534
subst 27470 27444 27469 27535 27464
+ 27467 8239
+ 1818 142
+ 27538 8241
= 27539 1
+ 64 127
+ 1 27541
+ 6425 27542
+ 3103 142
+ 5 27544
+ 1818 27545
= 27546 1
+ 6425 27541
+ 1 27548
+ 1818 27544
+ 5 27550
= 27551 8
+ 1818 8370
+ 3103 9301
= 27553 27554
spec 9316 64 9317
spec 27555 127 27556
refl 27549
law 27558
subst 27552 27548 27468 27557 27559
spec 9316 1 9317
spec 22542 27541 27561
subst 27547 27549 27469 27560 27562
+ 127 8239
+ 6425 27564
+ 142 8241
+ 1818 27566
= 27567 9301
= 27566 1
+ 127 64
+ 1 27570
+ 142 3103
+ 5 27572
= 27573 8
spec 7574 64 7575
refl 27571
law 27576
subst 27574 27570 27541 27575 27577
spec 7314 64 21087
subst 27569 27571 27542 27578 27579
refl 27565
law 27581
subst 27568 27564 27542 27580 27582
+ 27538 1
+ 1818 143
= 27584 27585
+ 2465 5
+ 27587 1
= 27588 9312
all 27589
spec 23 6425 2679
spec 27590 127 27591
spec 27586 8239 27592
subst 27540 27565 27543 27583 27593
subst 27540 27543 27469 27563 27594
+ 27467 24172
+ 27538 24829
= 27597 27584
= 24829 1
= 24829 59
subst 27600 6 5688 5743 27420
subst 27599 8278 8239 8302 27601
refl 27596
law 27603
subst 27598 24172 8239 27602 27604
= 27442 27429
= 27441 1
= 27441 1592
subst 27608 6 5688 5743 27459
subst 27607 27479 27467 27510 27609
refl 27426
law 27611
subst 27606 8221 27467 27610 27612
subst 27443 27596 27537 27605 27613
subst 27443 27537 27469 27595 27614
subst 27443 27469 27444 27536 27615
subst 27443 27444 27427 27466 27616
mp 27428 27440 27617
mp 27400 27425 27618
mp 15916 2679 27619
intro 27620
gen 27621
mp 131 2679 27622
intro 27623
dne 27624
intro 27625
intro 27626
gen 27627
gen 27628
gen 27629
mp 242 27399 27630
intro 27631
= 11314 0
= 208 0
imp 27633 27634
imp 232 27635
all 27636
= 6454 0
imp 27638 13661
ind 232
mp 27639 27640 13676
= 9 0
nz 8
law 27643
addS 5 1
law 27645
subst 11316 11314 9 27646 11320
subst 11313 11314 0 2679 27647
mp 27642 27644 27648
intro 27649
dne 27650
intro 27651
intro 27652
gen 27653
mp 27637 27641 27654
gen 27655
mp 234 27632 27656
intro 27657
spec 16324 1 16325
spec 2708 5 27659
spec 17467 1 17468
mp 123 27661 2679
mp 202 27662 2679
mp 201 27660 27663
mp 219 27664 2679
mp 18735 18736 27665
intro 27666
dne 27667
intro 27668
intro 27669
gen 27670
gen 27671
mp 230 27658 27672
intro 27673
mp 207 24448 2679
spec 437 1 2679
+ 434 5
= 27677 1
= 1 148
refl 150
law 27680
subst 27679 150 17 2679 27681
subst 1472 17 150 27682 8118
= 27677 143
+ 7254 1
+ 7307 5
= 27686 1
+ 7307 1
= 27688 7581
spec 8272 127 8273
spec 27689 1 27690
subst 27687 7310 7565 7579 27691
= 27677 13
refl 480
law 27694
subst 27693 394 7254 21624 27695
subst 27678 27685 7565 27692 27696
subst 27678 7565 7562 7596 27697
subst 27684 208 5 15510 27698
subst 27678 150 17 27683 27699
mp 2699 27676 27700
intro 27701
mp 439 2679 27702
intro 27703
gen 27704
mp 211 27675 27705
intro 27706
dne 27707
mp 2702 2679 27708
intro 27709
= 127 128
subst 27711 0 1 4895 6922
subst 13136 25 5 2679 27712
mp 37 2679 27713
intro 27714
dne 27715
mp 2702 2679 27716
intro 27717
mp 207 27710 27718
intro 27719
dne 27720
mp 2702 2679 27721
intro 27722
gen 27723
mp 122 2679 27724
intro 27725
dne 27726
intro 27727
intro 27728
gen 27729
gen 27730
mp 226 27674 27731
intro 27732
= 8 183
imp 27734 89
all 27735
imp 27736 89
imp 361 27737
all 27738
imp 221 27739
all 27740
imp 112 89
imp 27742 1444
all 27743
ind 221
mp 112 2679 2714
intro 27746
dne 27747
intro 27748
gen 27749
mp 27744 27745 27750
spec 189 17 9861
spec 26057 1 2679
imp 1012 13373
spec 190 17 2679
spec 27754 1 27755
mp 136 27756 2679
subst 13349 208 5 15510 27757
mp 2702 2679 27758
intro 27759
mp 680 27753 27760
mp 676 27752 27761
subst 24816 208 5 15510 27762
mp 12406 2679 27763
intro 27764
gen 27765
mp 211 27675 27766
intro 27767
dne 27768
mp 27737 2679 27769
intro 27770
spec 112 6 2679
subst 24750 0 1 4895 27772
mp 27737 2679 27773
intro 27774
mp 207 27771 27775
intro 27776
dne 27777
intro 27778
gen 27779
intro 27780
gen 27781
mp 27741 27751 27782
mp 222 27733 27783
intro 27784
imp 27634 89
= 6 208
imp 27787 89
all 27788
imp 27789 89
imp 27786 27790
imp 213 27791
all 27792
imp 13661 89
= 0 208
imp 27795 89
all 27796
imp 27797 89
imp 27794 27798
ind 213
mp 13661 2679 12519
intro 27801
dne 27802
intro 27803
mp 27799 27800 27804
= 208 208
spec 27788 1 2679
refl 208
law 27808
mp 27806 27807 27809
intro 27810
intro 27811
intro 27812
gen 27813
mp 27793 27805 27814
mp 214 27785 27815
intro 27816
mp 201 27660 2679
spec 125 1 2679
spec 124 5 27819
subst 515 5 1 2679 5395
mp 261 27820 27821
mp 219 27818 27822
mp 18735 18736 27823
intro 27824
intro 27825
gen 27826
gen 27827
mp 205 27817 27828
intro 27829
nz 1
law 27831
= 11314 5727
= 8426 6454
imp 27834 9774
+ 1 183
= 27836 13
= 183 5
imp 27837 27838
all 27839
spec 46 208 2679
spec 27840 0 27841
spec 27835 5 27842
subst 23024 5 5727 6926 2679
subst 11317 8359 7 23034 11322
subst 11317 7 5727 27844 27845
mp 27833 27843 27846
mp 27634 27832 27847
mp 89 2679 27848
intro 27849
gen 27850
mp 194 2679 27851
intro 27852
dne 27853
intro 27854
gen 27855
mp 197 27830 27856
intro 27857
spec 13403 1 2679
+ 394 5
= 27860 208
= 1 150
refl 25
law 27863
subst 27862 25 5 2679 27864
subst 515 5 25 27865 5395
= 27860 1
+ 51 42
s 25
s 150
= 1 27870
= 27870 1
+ 42 51
+ 5674 51
= 27874 1
+ 1 5690
spec 7604 17 7606
+ 1 5724
+ 5 7283
= 27879 8
refl 27878
law 27881
subst 27880 5724 5690 7282 27882
+ 5674 1
= 27884 8257
spec 22 17 7617
spec 27885 51 27886
subst 27875 27878 27876 27883 27887
subst 27875 27876 27868 27877 27888
s 42
= 1 27874
+ 42 0
s 27892
+ 5674 0
s 27894
= 27895 208
add0 42
law 27897
refl 27893
law 27899
subst 27896 27892 42 27898 27900
addS 42 0
law 27902
subst 27875 27893 27890 27901 27903
refl 27873
law 27905
subst 27891 27873 27890 27904 27906
= 27870 208
refl 27869
law 27909
subst 27908 25 42 14576 27910
subst 27872 27890 27873 27907 27911
subst 27872 27873 27868 27889 27912
subst 27871 27869 27868 27913 27910
+ 7254 5
= 27915 1
+ 51 150
= 27917 298
refl 8268
law 27919
subst 27918 25 42 14576 27920
= 27685 7310
spec 8272 17 8273
spec 27922 1 27923
subst 27916 8268 27868 27921 27924
= 27860 13
refl 184
law 27927
subst 27926 183 5690 7297 27928
subst 27867 8267 27868 27925 27929
subst 27867 27868 27869 27914 27930
subst 27861 25 5 27866 27931
mp 185 27859 27932
intro 27933
mp 13405 2679 27934
intro 27935
gen 27936
mp 122 2679 27937
intro 27938
dne 27939
intro 27940
gen 27941
gen 27942
mp 191 27858 27943
intro 27944
spec 145 1 2679
+ 128 5
= 27947 18
= 7332 128
= 7331 127
imp 27949 27950
= 18217 8
= 18216 5
imp 27952 27953
all 27954
spec 40 128 2679
spec 27955 17 27956
spec 27951 5 27957
+ 7331 17
= 27959 1
+ 1 5674
+ 148 5
= 1 27962
= 27962 1
+ 7248 5
= 27965 1
+ 5 5694
spec 32 127 8261
+ 17 7331
= 27969 25
refl 8257
law 27971
subst 27970 128 5694 7576 27972
+ 7248 1
+ 17 143
= 27974 27975
spec 20611 127 20612
spec 27976 1 27977
subst 27966 8257 27967 27973 27978
subst 27966 27967 27961 27968 27979
= 27962 13
refl 174
law 27982
subst 27981 150 5674 14863 27983
subst 27964 27884 27961 27980 27984
subst 27963 174 27961 27985 27983
+ 5694 5
+ 7598 17
= 27988 1
+ 1 150
+ 5 148
= 27991 8
refl 27990
law 27993
subst 27992 150 5674 14863 27994
spec 7616 5 7618
subst 27989 27990 27961 27995 27996
= 27959 42
refl 27947
law 27999
subst 27998 128 5694 7576 28000
subst 27960 27987 27961 27997 28001
subst 27960 27961 174 27986 28002
subst 27960 174 18 2679 28003
mp 27948 27958 28004
mp 129 27946 28005
intro 28006
mp 147 2679 28007
intro 28008
gen 28009
mp 177 2679 28010
intro 28011
dne 28012
intro 28013
gen 28014
gen 28015
gen 28016
mp 182 27945 28017
intro 28018
= 26566 161
imp 28020 89
all 28021
imp 28022 89
= 26578 4438
imp 28024 89
all 28025
imp 28026 89
+ 6425 1592
+ 4438 28028
= 28029 161
spec 28025 28028 2679
+ 1818 64
+ 3634 28032
= 28033 5676
= 1 20505
refl 858
law 28036
subst 28035 858 142 2679 28037
subst 5679 142 858 28038 5685
* 20505 5
+ 1818 28040
+ 3634 28041
* 20505 1
= 28042 28043
= 1 7331
subst 28045 128 17 2679 7404
subst 1472 17 128 28046 8118
= 28042 1
+ 6425 2465
+ 3715 28049
+ 64 28050
* 858 128
* 20505 7331
= 1 28053
= 28053 1
+ 5 755
* 28056 5694
+ 17 591
* 28058 7598
= 28059 1
+ 64 6425
+ 3715 2465
+ 28061 28062
+ 3103 1818
+ 14299 3621
+ 28064 28065
= 28066 1
+ 6425 28062
+ 64 28068
+ 1818 28065
+ 3103 28070
= 28071 8370
+ 1818 20583
+ 14299 9301
= 28073 28074
spec 9316 3715 9317
spec 28075 2465 28076
refl 28069
law 28078
subst 28072 28068 28050 28077 28079
+ 28064 1
= 28081 27554
spec 8414 6425 8415
spec 28082 28062 28083
subst 28067 28069 28051 28080 28084
* 5 5694
* 755 5694
+ 28086 28087
* 17 7598
* 591 7598
+ 28089 28090
= 28091 1
+ 28061 28087
+ 28064 28090
= 28094 28081
= 28090 1
+ 1559 4438
+ 3626 3634
= 28098 1
+ 3715 4438
+ 14299 3634
= 28101 20583
refl 28100
law 28103
subst 28102 4438 2465 4441 28104
+ 1 3634
= 28098 28106
refl 28097
law 28108
subst 28107 1559 3715 4506 28109
subst 28099 28100 28062 28105 28110
spec 15320 1 15321
spec 7844 127 28112
subst 28096 28097 28062 28111 28113
refl 28093
law 28115
subst 28095 28087 28062 28114 28116
+ 1 28090
= 28091 28118
= 28089 1
+ 59 6425
+ 69 1818
= 28122 9302
refl 28121
law 28124
subst 28123 59 64 3727 28125
spec 20717 1 20718
spec 72 127 28127
subst 28120 28121 28061 28126 28128
refl 28088
law 28130
subst 28119 28086 28061 28129 28131
subst 28092 28093 28063 28117 28132
* 28058 1
+ 70 2882
= 28134 28135
* 150 1
+ 330 59
= 28137 28138
all 28139
spec 80 5 2679
spec 28140 755 28141
spec 28136 5694 28142
subst 28060 28088 28063 28133 28143
subst 28060 28063 28051 28085 28144
* 28056 128
* 28058 7331
= 28147 28134
refl 28146
law 28149
subst 28148 128 5694 7576 28150
* 1 7331
= 28053 28152
spec 14645 5 14646
refl 28052
law 28155
subst 28153 858 28056 28154 28156
subst 28055 28146 28057 28151 28157
subst 28055 28057 28051 28145 28158
subst 28054 28052 28051 28159 28156
+ 3715 6425
+ 64 28161
+ 2465 28162
+ 14299 1818
+ 3103 28164
+ 3621 28165
= 28166 1
+ 2465 28161
+ 64 28168
+ 3621 28164
+ 3103 28170
= 28171 8370
= 28170 1
+ 2465 6425
+ 3715 28174
+ 3621 1818
+ 14299 28176
= 28177 20583
+ 3621 1
+ 1 3621
= 28179 28180
spec 15 2465 2679
spec 28181 6425 28182
refl 28175
law 28184
subst 28178 28174 28049 28183 28185
+ 3621 20583
+ 14299 28179
= 28187 28188
+ 2454 8
+ 2454 1
+ 5 28191
= 28190 28192
all 28193
spec 34 2465 2679
spec 28194 3715 28195
spec 28189 6425 28196
subst 28173 28175 28050 28186 28197
refl 28169
law 28199
subst 28172 28168 28050 28198 28200
+ 3621 8370
+ 3103 28179
= 28202 28203
spec 28194 64 28195
spec 28204 28161 28205
subst 28167 28169 28051 28201 28206
* 858 1
+ 6425 28208
+ 2465 28209
+ 3621 28041
= 28211 28179
= 28041 1
+ 64 3715
+ 6425 28214
+ 3103 14299
+ 1818 28216
= 28217 1
+ 6425 3715
+ 64 28219
+ 1818 14299
+ 3103 28221
= 28222 8370
spec 9303 3715 9304
refl 28220
law 28225
subst 28223 28219 28161 28224 28226
spec 27555 3715 27556
subst 28218 28220 28162 28227 28228
= 28041 9301
= 28040 1
* 28056 1
* 28058 5
= 28233 1
+ 59 1559
+ 69 3626
= 28236 1
+ 64 1559
+ 3103 3626
= 28239 8370
refl 28238
law 28241
subst 28240 1559 3715 4506 28242
= 28236 15291
refl 28235
law 28245
subst 28244 59 64 3727 28246
subst 28237 28238 28214 28243 28247
spec 28136 1 28142
subst 28234 28235 28214 28248 28249
= 28040 64
refl 28208
law 28252
subst 28251 858 28056 28154 28253
subst 28231 28232 28214 28250 28254
refl 28209
law 28256
subst 28230 28208 28214 28255 28257
subst 28213 28215 28162 28229 28258
refl 28210
law 28260
subst 28212 28209 28162 28259 28261
+ 1 28041
= 28042 28263
+ 4438 28209
refl 28265
law 28266
subst 28264 4438 2465 4441 28267
subst 28048 28210 28163 28262 28268
subst 28048 28163 28051 28207 28269
subst 28048 28051 28052 28160 28270
subst 28044 128 17 28047 28271
subst 28034 858 142 28039 28272
mp 28030 28031 28273
intro 28274
mp 28027 2679 28275
intro 28276
gen 28277
mp 131 2679 28278
intro 28279
dne 28280
mp 28023 2679 28281
intro 28282
gen 28283
mp 146 2679 28284
intro 28285
dne 28286
intro 28287
intro 28288
gen 28289
gen 28290
gen 28291
gen 28292
mp 173 28019 28293
intro 28294
+ 2416 1
= 28296 148
imp 28297 89
all 28298
imp 28299 89
+ 2419 1
= 28301 2416
imp 28302 89
all 28303
imp 28304 89
+ 2416 8
= 28306 148
spec 28303 8 2679
+ 2419 18
= 28309 5694
+ 20505 1
= 28309 28311
= 28309 1
+ 5 7304
+ 1 28314
+ 858 128
+ 20505 7331
= 1 28317
= 28317 1
+ 28056 5694
+ 28058 7598
= 28321 1
+ 1 7304
+ 5 28323
spec 32 7304 8261
+ 755 5694
+ 5 28326
+ 591 7598
+ 17 28328
= 28329 25
= 28328 1
+ 1 2416
+ 5 2419
= 28333 8
spec 14645 127 14646
refl 28332
law 28336
subst 28334 2416 7304 28335 28337
+ 901 8
+ 5 14773
= 28339 28340
all 28341
spec 34 755 2679
spec 28342 1 28343
spec 7274 127 28344
subst 28331 28332 28323 28338 28345
refl 28327
law 28347
subst 28330 28326 28323 28346 28348
+ 28058 1
+ 17 7272
= 28350 28351
spec 20611 755 20612
spec 28352 5694 28353
subst 28322 28327 28324 28349 28354
subst 28322 28324 28315 28325 28355
+ 28056 128
+ 28058 7331
= 28358 28350
refl 28357
law 28360
subst 28359 128 5694 7576 28361
+ 1 7331
= 28317 28363
refl 28316
law 28365
subst 28364 858 28056 28154 28366
subst 28319 28357 28320 28362 28367
subst 28319 28320 28315 28356 28368
subst 28318 28316 28315 28369 28366
+ 7304 13
+ 142 591
+ 28372 5915
= 28373 1
+ 1 28056
+ 127 28375
+ 5 28058
+ 142 28377
= 28378 1
+ 127 28056
+ 1 28380
+ 142 28058
+ 5 28382
= 28383 8
+ 142 25
= 28385 27975
spec 7586 5 7587
spec 28386 755 28387
refl 28381
law 28389
subst 28384 28380 28314 28388 28390
spec 7314 28056 21087
subst 28379 28381 28315 28391 28392
+ 755 13
+ 127 28394
+ 591 5915
+ 142 28396
= 28397 143
= 28396 1
+ 1 858
+ 5 20505
= 28401 8
refl 28400
law 28403
subst 28402 858 28056 28154 28404
spec 7274 5 28344
subst 28399 28400 28375 28405 28406
refl 28395
law 28408
subst 28398 28394 28375 28407 28409
+ 28372 1
+ 142 7272
= 28411 28412
= 15041 7583
all 28414
spec 23 127 2679
spec 28415 755 28416
spec 28413 13 28417
subst 28374 28395 28376 28410 28418
subst 28374 28376 28315 28393 28419
+ 7304 8
+ 28372 18
= 28422 28411
refl 28421
law 28424
subst 28423 8 13 8396 28425
+ 1 18
= 28309 28427
refl 28306
law 28429
subst 28428 2416 7304 28335 28430
subst 28313 28421 28371 28426 28431
subst 28313 28371 28315 28420 28432
subst 28313 28315 28316 28370 28433
subst 28312 128 17 28047 28434
subst 28310 858 142 28039 28435
mp 28307 28308 28436
intro 28437
mp 28305 2679 28438
intro 28439
gen 28440
mp 131 2679 28441
intro 28442
dne 28443
mp 28300 2679 28444
intro 28445
gen 28446
mp 146 2679 28447
intro 28448
dne 28449
intro 28450
intro 28451
gen 28452
gen 28453
gen 28454
gen 28455
mp 160 28295 28456
intro 28457
= 7312 17
spec 13390 8 2679
+ 755 18
= 28461 1
= 28461 13
= 1 18216
subst 28464 7331 127 2679 18345
subst 2502 127 7331 28465 8226
+ 1 7598
+ 18216 5
= 1 28468
= 28468 1
+ 18512 5
= 28471 1
+ 5 7573
spec 32 142 8261
+ 17 858
= 28475 25
spec 7262 1 7263
refl 7313
law 28478
subst 28476 143 7573 28477 28479
+ 18512 1
+ 17 7260
= 28481 28482
spec 20611 142 20612
spec 28483 1 28484
subst 28472 7313 28473 28480 28485
subst 28472 28473 28467 28474 28486
= 28468 13
spec 7262 5 7263
refl 7332
law 28490
subst 28488 7331 7598 28489 28491
subst 28470 7615 28467 28487 28492
subst 28469 7332 28467 28493 28491
+ 142 13
+ 755 5915
= 28496 1
+ 5 18216
= 28498 8
refl 28363
law 28500
subst 28499 7331 7598 28489 28501
spec 7275 1 7276
spec 7585 5 28503
subst 28497 28363 28467 28502 28504
= 28461 7260
refl 7312
law 28507
subst 28506 8 13 8396 28508
subst 28462 28495 28467 28505 28509
subst 28462 28467 7332 28494 28510
subst 28463 7331 127 28466 28511
subst 28462 128 17 28047 28512
mp 28459 28460 28513
intro 28514
mp 13392 2679 28515
intro 28516
gen 28517
mp 131 2679 28518
intro 28519
dne 28520
mp 20186 2679 28521
intro 28522
gen 28523
mp 131 2679 28524
intro 28525
dne 28526
intro 28527
intro 28528
gen 28529
gen 28530
gen 28531
mp 141 28458 28532
intro 28533
= 5727 1
spec 121 0 2679
= 5729 1
subst 28537 5 1 2679 5733
mp 28535 28536 28538
intro 28539
intro 28540
gen 28541
gen 28542
mp 126 28534 28543
intro 28544
= 6449 208
spec 115 51 2679
subst 1415 208 298 6468 27809
subst 6453 298 208 28548 6451
mp 28546 28547 28549
intro 28550
gen 28551
mp 118 28545 28552
intro 28553
spec 110 1 2679
mp 3 28555 8089
intro 28556
gen 28557
mp 113 28554 28558
intro 28559
= 6454 1
spec 105 0 2679
mp 28561 28562 6458
intro 28563
gen 28564
mp 108 28560 28565
intro 28566
* 1 0
= 28568 0
spec 100 0 2679
mul0 1
law 28571
mp 28569 28570 28572
intro 28573
gen 28574
mp 103 28567 28575
intro 28576
spec 95 1 2679
mp 56 28578 21203
intro 28579
gen 28580
mp 98 28577 28581
intro 28582
spec 90 51 2679
mp 53 28584 8292
intro 28585
gen 28586
mp 93 28583 28587
intro 28588
* 69 208
* 17 236
= 28590 28591
imp 84 28592
all 28593
* 59 0
* 5 28568
= 28595 28596
ind 84
* 69 0
= 28599 1
= 8050 70
= 1 8049
refl 28568
law 28603
subst 28602 28568 0 28572 28604
subst 28601 0 28568 28605 8055
subst 2900 8049 28596 28606 8056
mul0 59
law 28608
subst 28600 0 28596 28607 28609
mp 28597 28598 28610
* 739 6
= 28612 1
+ 82 69
* 739 5
+ 28615 739
= 28616 1
+ 83 69
+ 23659 739
= 28619 1
+ 59 5
* 17 28621
+ 69 17
* 127 28623
= 28624 330
= 1 27447
mulS 5 1
law 28627
refl 236
law 28629
subst 28626 236 28621 28628 28630
refl 28622
law 28632
subst 28625 28621 236 28631 28633
= 1 28624
* 127 1457
+ 23659 330
= 28636 28637
spec 21473 59 21474
spec 28638 5 28639
subst 28635 28622 28618 28640 28633
subst 28620 28622 28591 28634 28641
= 28616 22837
refl 28614
law 28644
subst 28643 82 83 2679 28645
subst 28617 28618 28591 28642 28646
mulS 69 1
law 28648
subst 28613 28614 28591 28647 28649
intro 28650
gen 28651
mp 28594 28611 28652
gen 28653
gen 28654
mp 87 28589 28655
intro 28656
* 2365 5
= 28658 1
* 1 18
* 5 2365
= 28661 1
+ 3724 64
+ 6425 3103
= 28664 1
+ 70 64
+ 163 3103
= 28667 12841
spec 66 1 2679
spec 65 5 28669
refl 28666
law 28671
subst 28668 64 59 28670 28672
= 28664 6523
spec 65 17 28669
refl 28663
law 28676
subst 28674 3724 70 28675 28677
subst 28665 28666 77 28673 28678
* 5 128
+ 6425 59
= 28680 28681
spec 73 17 8299
spec 28682 5 28683
subst 28662 28663 77 28679 28684
* 2365 1
* 1 2365
= 28686 28687
spec 66 18 2679
spec 28688 1 28689
subst 28659 28660 77 28685 28690
gen 28691
gen 28692
gen 28693
mp 81 28657 28694
intro 28695
* 17 11314
+ 69 235
= 28697 28698
imp 72 28699
all 28700
* 5 6454
+ 59 8049
= 28702 28703
ind 72
* 17 5727
= 28706 1
+ 59 0
+ 69 0
= 28709 1457
refl 28708
law 28711
subst 28710 0 8049 8056 28712
= 1 28709
add0 59
law 28715
subst 28714 28708 59 28716 28712
subst 25308 28708 28703 28713 28717
= 28706 70
refl 28702
law 28720
subst 28719 6454 1 6458 28721
subst 28707 59 28703 28718 28722
mp 28704 28705 28723
* 127 11315
= 28725 1
* 17 9
* 127 11302
= 28728 1
+ 68 17
* 127 18
+ 28731 127
= 28732 1
+ 71 17
+ 739 163
+ 28735 127
= 28736 1
+ 70 17
+ 69 28738
+ 163 127
+ 739 28740
= 28741 1655
mulS 17 1
law 28743
subst 27368 235 28738 28744 27370
refl 28739
law 28746
subst 28742 28738 235 28745 28747
+ 28735 1
+ 739 12841
= 28749 28750
+ 13139 1
+ 1686 8
= 28752 28753
all 28754
spec 23 69 2679
spec 28755 70 28756
spec 28751 17 28757
subst 28737 28739 28698 28748 28758
= 28732 5694
refl 28730
law 28761
subst 28760 68 71 2679 28762
subst 28733 28734 28698 28759 28763
mulS 17 8
law 28765
subst 28729 28730 28698 28764 28766
= 28725 330
refl 28697
law 28769
subst 28768 11314 9 27646 28770
subst 28726 28727 28698 28767 28771
intro 28772
gen 28773
mp 28701 28724 28774
gen 28775
gen 28776
mp 75 28696 28777
intro 28778
= 236 6514
imp 65 28780
all 28781
= 28568 48
ind 65
= 8049 1
subst 28785 0 48 6389 28572
mp 28783 28784 28786
= 27447 1
= 28623 1
spec 62 1 2679
spec 61 5 28790
subst 6517 6514 6516 28791 6534
= 28623 42
refl 28621
law 28794
subst 28793 59 64 2679 28795
subst 28789 6516 6514 28792 28796
subst 28788 28621 6514 28797 28628
intro 28798
gen 28799
mp 28782 28787 28800
gen 28801
mp 67 28779 28802
intro 28803
* 6 208
+ 236 208
= 28805 28806
imp 61 28807
all 28808
+ 28568 0
= 24583 28810
ind 61
= 24587 1
+ 8049 0
= 1 28814
add0 28568
law 28816
refl 28810
law 28818
subst 28815 28810 28568 28817 28819
subst 2900 28568 28810 28820 28605
subst 28813 0 28810 28821 24591
mp 28811 28812 28822
* 183 6
= 28824 1
+ 13417 183
= 28826 1
+ 60 6
+ 69 5
+ 28829 183
= 28830 1
+ 60 5
s 28832
+ 28829 17
s 28834
= 28835 1
+ 28621 1
s 28837
+ 28623 5
s 28839
= 28840 1
+ 28621 208
+ 28623 6
= 28843 8426
refl 28842
law 28845
subst 28844 28621 236 28631 28846
= 1 28843
addS 28621 1
law 28849
subst 28848 28842 28838 28850 28846
subst 28841 28842 28806 28847 28851
= 28835 208
+ 28829 1
+ 1457 5
= 28854 28855
+ 828 1
+ 1655 5
= 28857 28858
all 28859
spec 29 59 2679
spec 28860 1 28861
spec 28856 5 28862
refl 28833
law 28864
subst 28853 28832 28837 28863 28865
subst 28836 28838 28806 28852 28866
addS 60 5
law 28868
subst 28831 28833 28806 28867 28869
= 28826 27836
subst 28871 58 60 2679 24704
subst 28827 28828 28806 28870 28872
mulS 6 1
law 28874
subst 28825 24702 28806 28873 28875
intro 28876
gen 28877
mp 28809 28823 28878
gen 28879
mp 63 28804 28880
intro 28881
* 51 208
= 28883 208
imp 56 28884
all 28885
= 25079 0
ind 56
mp 28887 28888 25159
* 51 6
= 28890 1
+ 55 51
+ 557 51
= 28893 1
+ 55 0
s 28895
+ 557 0
s 28897
= 28898 1
subst 25237 55 1 2679 25239
= 28898 208
add0 55
law 28902
refl 28896
law 28904
subst 28901 28895 55 28903 28905
subst 28899 25230 208 28900 28906
addS 55 0
law 28908
subst 28894 28896 208 28907 28909
mulS 51 1
law 28911
subst 28891 28892 208 28910 28912
intro 28913
gen 28914
mp 28886 28889 28915
mp 57 28882 28916
intro 28917
= 8289 1
+ 28568 1
+ 8049 5
= 28921 1
= 28921 13
refl 28920
law 28924
subst 28923 28568 0 28572 28925
subst 28922 2 1 8089 28926
mulS 1 0
law 28928
subst 28919 28920 1 28927 28929
gen 28930
mp 54 28918 28931
intro 28932
* 0 208
= 28934 0
imp 49 28935
all 28936
= 344 0
ind 49
mp 28938 28939 26977
* 0 6
= 28941 1
+ 48 0
+ 6379 0
= 28944 1
add0 48
law 28946
subst 28945 48 0 2679 28947
mulS 0 1
law 28949
subst 28942 28943 0 28948 28950
intro 28951
gen 28952
mp 28937 28940 28953
mp 50 28933 28954
intro 28955
= 128 25
imp 28957 15916
= 143 8
imp 28959 13158
all 28960
spec 40 17 2679
spec 28961 5 28962
spec 28958 1 28963
= 150 1
spec 14 5 6450
subst 5675 13 8 28966 2679
subst 28965 42 8 28967 14576
mp 36 28964 28968
intro 28969
gen 28970
gen 28971
gen 28972
mp 47 28956 28973
intro 28974
+ 17 208
= 28976 11314
imp 28977 37
imp 38 28978
all 28979
= 5727 6454
imp 28981 119
ind 38
subst 28537 6454 1 6458 2679
subst 1702 5727 1 28984 6926
intro 28985
mp 28982 28983 28986
= 27869 9
inj 25 8
law 28989
+ 127 6
= 28991 1
subst 28992 11314 9 27646 2679
= 1 28991
addS 17 1
law 28995
refl 28976
law 28997
subst 28994 28976 27869 28996 28998
subst 27872 28976 9 28993 28999
mp 28988 28990 29000
mp 36 2679 29001
intro 29002
intro 29003
gen 29004
mp 28980 28987 29005
gen 29006
gen 29007
mp 41 28975 29008
intro 29009
+ 127 18
= 29011 1
+ 2365 5
= 29013 1
+ 15093 1
= 29015 21333
spec 20611 17 20612
spec 29016 1 29017
= 29013 13
spec 5695 5 5696
refl 19
law 29021
subst 29019 18 5915 29020 29022
subst 29014 10411 31 29018 29023
= 1 29013
+ 2365 1
= 29026 21332
spec 7334 5 7335
spec 29027 1 29028
subst 29025 19 20 29029 29022
subst 29012 19 31 29024 29030
gen 29031
gen 29032
gen 29033
mp 35 29010 29034
intro 29035
+ 17 13
+ 150 17
= 1 29038
spec 7334 1 7335
spec 20610 5 29040
refl 26
law 29042
subst 29039 26 29037 29041 29043
= 29011 128
refl 20
law 29046
subst 29045 8 13 8396 29047
subst 29012 29037 26 29044 29048
subst 29014 20 26 29049 29029
gen 29050
gen 29051
gen 29052
mp 30 29036 29053
intro 29054
+ 18 208
+ 17 11314
= 29056 29057
imp 21 29058
all 29059
+ 8 0
+ 5 6454
= 29061 29062
ind 21
+ 18 0
= 29065 1
= 1 5727
refl 6454
law 29068
subst 29067 6454 1 6458 29069
subst 11081 1 6454 29070 8092
add0 8
law 29072
subst 29066 8 29062 29071 29073
mp 29063 29064 29074
+ 2365 6
= 29076 1
s 19
s 29013
= 29079 1
s 20
s 29011
= 29082 1
+ 17 9
+ 127 11302
= 29085 128
refl 29084
law 29087
subst 29086 9 11314 27647 29088
= 1 29085
addS 17 8
law 29091
subst 29090 29084 29081 29092 29088
subst 29083 29084 29057 29089 29093
= 29079 208
refl 29078
law 29096
subst 29095 19 20 2679 29097
subst 29080 29081 29057 29094 29098
addS 18 1
law 29100
subst 29077 29078 29057 29099 29101
intro 29102
gen 29103
mp 29060 29075 29104
gen 29105
gen 29106
mp 24 29055 29107
intro 29108
= 11314 10388
imp 14 29110
all 29111
= 6454 2
ind 14
= 1 15031
refl 2
law 29116
subst 29115 2 1 8089 29117
subst 28535 1 2 29118 6458
mp 29113 29114 29119
spec 11 1 2679
spec 10 5 29121
subst 10390 10388 10332 29122 10396
subst 11324 8 13 2679 11326
subst 11313 10332 10388 29123 29124
subst 11317 9 10388 29125 27646
intro 29126
gen 29127
mp 29112 29120 29128
gen 29129
mp 16 29109 29130
intro 29131
+ 6 208
s 11314
= 29133 29134
imp 10 29135
all 29136
+ 208 0
= 29138 6455
ind 10
+ 6 0
= 29141 1
subst 27787 1 6454 29070 27809
add0 208
law 29144
subst 29142 208 6455 29143 29145
mp 29139 29140 29146
+ 183 6
= 29148 1
s 7
s 23022
= 29151 1
s 9
s 11302
= 29154 208
refl 29153
law 29156
subst 29155 9 11314 27647 29157
= 29151 208
refl 29150
law 29160
subst 29159 7 9 2679 29161
subst 29152 29153 29134 29158 29162
addS 6 1
law 29164
subst 29149 29150 29134 29163 29165
intro 29166
gen 29167
mp 29137 29147 29168
gen 29169
mp 12 29132 29170
intro 29171
+ 0 208
= 29173 208
imp 3 29174
all 29175
= 25176 0
ind 3
mp 29177 29178 25178
+ 0 6
= 29180 1
s 2
s 15031
= 29183 208
refl 29182
law 29185
subst 29184 2 1 2679 29186
addS 0 1
law 29188
subst 29181 29182 208 29187 29189
intro 29190
gen 29191
mp 29176 29179 29192
mp 4 29172 29193"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 1 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 * n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 * n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 * n4) = n3)))))))) :=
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
