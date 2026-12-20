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
s 1
v n0
+ 2 3
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 5 3
v n3
= 27 28
imp 29 7
all 30
imp 31 7
imp 32 7
+ 1 3
* 1 11
s 35
= 34 36
imp 37 7
all 38
imp 39 7
v n2
* 3 36
+ 42 0
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
s 41
+ 51 3
v n7
= 52 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 51 28
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 11
= 5 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
v n8
= 12 75
imp 76 7
all 77
imp 78 7
= 12 28
imp 80 7
all 81
imp 82 7
imp 83 18
imp 79 84
all 85
s 58
+ 87 3
s 51
* 89 28
s 90
= 88 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 58
= 5 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 86 104
imp 86 7
= 59 91
imp 107 7
all 108
imp 109 7
+ 96 11
= 5 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 110 116
imp 117 7
imp 106 118
imp 119 7
imp 105 120
imp 121 7
imp 74 122
imp 57 123
all 124
all 125
s 5
+ 127 3
s 13
* 129 11
s 130
= 128 131
imp 132 7
all 133
imp 134 7
* 3 131
+ 136 5
= 41 137
imp 138 7
all 139
imp 140 7
imp 141 7
imp 135 142
imp 143 7
imp 144 7
imp 126 145
imp 146 7
imp 147 7
imp 50 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
* 75 53
= 52 157
imp 158 7
all 159
imp 160 7
v n9
* 162 75
= 12 163
imp 164 7
all 165
imp 166 7
imp 167 84
all 168
imp 169 104
imp 169 7
imp 171 118
imp 172 7
imp 170 173
imp 174 7
imp 74 175
imp 161 176
all 177
all 178
s 28
+ 180 3
v n6
* 182 13
s 183
* 184 11
s 185
= 181 186
imp 187 7
all 188
imp 189 7
* 3 186
+ 191 28
= 41 192
imp 193 7
all 194
imp 195 7
imp 196 7
imp 190 197
imp 198 7
imp 199 7
imp 179 200
imp 201 7
imp 202 7
imp 50 203
imp 204 7
imp 205 7
all 206
imp 207 7
imp 208 7
all 209
imp 210 7
+ 3 11
* 28 11
= 212 213
imp 211 214
imp 156 215
imp 33 216
imp 26 217
all 218
all 219
all 220
all 221"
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
imp 731 401
all 1187
imp 1179 1188
all 1189
all 1190
imp 231 89
all 1192
imp 1193 89
imp 1194 206
all 1195
imp 731 731
imp 102 1197
all 1198
imp 1199 89
imp 92 1200
imp 1201 89
imp 1202 89
imp 102 1203
imp 1204 89
all 1205
+ 69 1
= 1207 127
imp 1208 89
imp 819 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 692 1217
all 1218
all 1219
= 17 0
= 1 127
imp 1221 1222
+ 701 5
= 1224 142
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 819 1229
imp 1230 89
imp 874 1231
imp 1232 89
imp 1223 1233
imp 1234 89
imp 1211 1235
all 1236
all 1237
all 1238
all 1239
= 5 0
= 1 17
imp 1241 1242
+ 70 5
= 1244 127
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 249 1249
imp 1250 89
imp 688 1251
imp 1252 89
imp 1243 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
all 1259
imp 399 731
imp 606 1261
all 1262
imp 1263 89
imp 731 1264
imp 1265 89
imp 1266 89
imp 399 1267
imp 1268 89
imp 606 731
imp 399 1270
all 1271
imp 1272 89
imp 399 1273
imp 1274 89
imp 1275 89
imp 731 1276
imp 1277 89
imp 1269 1278
all 1279
all 1280
all 1281
= 701 18
imp 1283 89
all 1284
imp 1285 89
imp 1286 1171
imp 705 1287
all 1288
all 1289
all 1290
imp 1286 705
imp 1171 1292
all 1293
all 1294
all 1295
+ 17 163
+ 0 701
= 1297 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 1167
all 1306
all 1307
* 255 5
+ 142 1309
* 255 1
+ 127 1311
= 1310 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
+ 127 1309
+ 17 1311
= 1320 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 1310 1321
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1328 1335
imp 1319 1336
all 1337
all 1338
all 1339
all 1340
* 142 5
+ 127 1342
* 142 1
+ 17 1344
= 1343 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
+ 17 1342
+ 127 1344
= 1353 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1352 1361
all 1362
all 1363
all 1364
= 1344 127
imp 1366 89
all 1367
imp 1368 89
imp 1352 1328
imp 1369 1370
all 1371
all 1372
all 1373
all 1374
imp 1167 1305
all 1376
all 1377
imp 602 731
imp 606 1379
all 1380
imp 1381 89
imp 606 1382
imp 1383 89
imp 1384 89
imp 399 1385
imp 1386 89
imp 399 1379
all 1388
imp 1389 89
imp 606 1390
imp 1391 89
imp 1392 89
imp 731 1393
imp 1394 89
imp 1387 1395
imp 1319 1396
all 1397
all 1398
all 1399
all 1400
imp 1221 1241
= 7 142
imp 1403 89
all 1404
imp 1405 89
+ 757 1
= 1407 142
imp 1408 89
imp 1406 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 874 1414
imp 1415 89
imp 1402 1416
imp 1417 89
imp 1211 1418
all 1419
all 1420
all 1421
all 1422
imp 1241 206
imp 688 1214
imp 1425 89
imp 1424 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
all 1431
all 1432
= 444 255
imp 1434 89
all 1435
imp 1436 89
* 142 127
+ 1438 17
= 1439 255
imp 1440 89
imp 1437 1441
imp 1442 89
= 7 255
imp 1444 89
all 1445
imp 1446 89
+ 1342 1
= 1448 255
imp 1449 89
imp 1447 1450
imp 1451 89
= 127 5
= 17 1
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1452 1457
imp 1443 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
imp 1235 1211
imp 1418 1466
imp 874 1467
all 1468
all 1469
all 1470
all 1471
imp 1235 1208
imp 1418 1473
all 1474
all 1475
all 1476
all 1477
+ 142 701
= 1297 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1255 1486
all 1487
all 1488
all 1489
= 127 0
= 5 17
imp 1491 1492
= 184 142
imp 1494 89
all 1495
imp 1496 89
+ 1344 17
= 1498 127
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 768 1505
imp 1506 89
imp 1493 1507
imp 1508 89
imp 602 1270
all 1510
imp 1511 89
imp 399 1512
imp 1513 89
imp 1514 89
imp 606 1515
imp 1516 89
imp 1395 1517
imp 1509 1518
all 1519
all 1520
all 1521
all 1522
imp 1269 89
all 1524
imp 1525 89
imp 779 1526
all 1527
all 1528
all 1529
all 1526
all 1531
* 757 1
= 1533 163
imp 1534 89
all 1535
imp 1536 89
imp 1167 1537
all 1538
all 1539
all 1540
imp 1221 89
imp 1537 1167
imp 1542 1543
all 1544
all 1545
all 1546
= 701 255
imp 1548 89
all 1549
imp 1550 89
= 701 142
imp 1552 89
all 1553
imp 1554 89
imp 602 606
imp 659 1556
all 1557
imp 1558 89
imp 1555 1559
imp 1560 89
imp 1561 89
imp 1551 1562
imp 1563 89
* 17 255
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 142
= 59 1570
imp 1571 89
all 1572
imp 1573 89
* 17 127
= 59 1575
imp 1576 89
all 1577
imp 1578 89
imp 1574 1579
imp 1569 1580
imp 1564 1581
all 1582
all 1583
all 1584
all 1585
all 1586
imp 119 1167
all 1588
all 1589
= 55 17
imp 1591 89
all 1592
imp 1593 89
= 59 51
imp 1595 89
all 1596
imp 1597 89
imp 731 1598
imp 399 1599
all 1600
imp 1601 89
imp 97 1602
imp 1603 89
imp 1604 89
imp 1594 1605
imp 1606 89
imp 1179 1607
all 1608
all 1609
= 59 757
imp 1611 89
all 1612
imp 1613 89
imp 1614 399
imp 399 1614
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1188 1619
all 1620
all 1621
all 1622
imp 731 607
all 1624
imp 1614 731
imp 731 1614
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1625 1630
all 1631
all 1632
all 1633
= 59 1438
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
s 51
+ 1652 1
= 1653 127
imp 1654 89
all 1655
imp 1656 89
imp 400 89
imp 1658 1222
imp 606 1659
all 1660
imp 1661 89
imp 1657 1662
imp 1663 89
imp 705 89
* 555 391
= 184 1666
imp 1667 89
all 1668
imp 1669 89
v n10
* 1671 555
= 59 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 401
all 1677
imp 1678 421
imp 1678 89
imp 1680 435
imp 1681 89
imp 1679 1682
imp 1683 89
imp 322 1684
imp 1670 1685
all 1686
all 1687
* 391 255
s 1689
* 1690 5
s 1691
= 254 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 142
= 17 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
imp 1705 89
imp 1688 1706
imp 1707 89
imp 1708 89
imp 386 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1670 568
all 1718
all 1719
+ 142 127
s 1721
+ 1722 1
= 1723 1692
imp 1724 89
all 1725
imp 1726 89
+ 1697 1721
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1720 1736
imp 1737 89
imp 1738 89
imp 386 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 598 1747
imp 1717 1748
all 1749
all 1750
s 1666
= 184 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 1685
all 1757
all 1758
s 1690
* 1760 5
s 1761
= 254 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 142
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 386 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1756 568
all 1788
all 1789
= 1723 1762
imp 1791 89
all 1792
imp 1793 89
+ 1767 1721
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1790 1803
imp 1804 89
imp 1805 89
imp 386 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1150 1814
imp 1787 1815
all 1816
all 1817
imp 1751 1818
imp 1665 1819
imp 1664 1820
all 1821
all 1822
all 1823
imp 602 401
all 1825
= 184 506
imp 1827 89
all 1828
imp 1829 89
v n11
* 1831 1671
= 59 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 401
all 1837
imp 1838 421
imp 1838 89
imp 1840 435
imp 1841 89
imp 1839 1842
imp 1843 89
imp 322 1844
imp 1830 1845
all 1846
all 1847
* 501 5
s 1849
= 254 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 142
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1863 89
imp 1848 1864
imp 1865 89
imp 1866 89
imp 386 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 59 1671
imp 1876 89
all 1877
imp 1878 89
imp 1879 401
all 1880
imp 1881 421
imp 1881 89
imp 1883 435
imp 1884 89
imp 1882 1885
imp 1886 89
imp 322 1887
imp 554 1888
all 1889
all 1890
imp 1891 587
imp 1892 89
imp 1893 89
imp 386 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1830 1888
all 1903
all 1904
= 1723 1850
imp 1906 89
all 1907
imp 1908 89
+ 1855 1721
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1905 1918
imp 1919 89
imp 1920 89
imp 386 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1902 1929
imp 1875 1930
all 1931
all 1932
s 506
= 184 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 1845
all 1939
all 1940
s 501
* 1942 5
s 1943
= 254 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 142
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1941 1958
imp 1959 89
imp 1960 89
imp 386 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1938 1888
all 1970
all 1971
= 1723 1944
imp 1973 89
all 1974
imp 1975 89
+ 1949 1721
= 17 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1984 89
imp 1972 1985
imp 1986 89
imp 1987 89
imp 386 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1902 1996
imp 1969 1997
all 1998
all 1999
imp 1933 2000
imp 1826 2001
all 2002
all 2003
all 2004
all 2005
imp 207 123
imp 1167 2007
all 2008
all 2009
* 1671 506
+ 2011 1115
= 184 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1845
all 2017
all 2018
* 506 500
+ 2020 256
s 2021
* 2022 5
s 2023
= 254 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 142
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
imp 386 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 444 1944
imp 2050 89
all 2051
imp 2052 89
+ 1949 127
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 1972 2062
imp 2063 89
imp 2064 89
imp 386 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2016 1888
all 2074
all 2075
= 1723 2024
imp 2077 89
all 2078
imp 2079 89
+ 2029 1721
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2080 2086
imp 2087 89
imp 2088 89
imp 2076 2089
imp 2090 89
imp 2091 89
imp 386 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2073 2100
imp 2049 2101
all 2102
all 2103
imp 1406 2104
all 2105
imp 1751 2106
imp 1665 2107
imp 1664 2108
all 2109
all 2110
all 2111
= 1653 17
imp 2113 89
all 2114
imp 2115 89
imp 1658 1242
imp 399 2117
all 2118
imp 2119 89
imp 2116 2120
imp 2121 89
imp 1167 89
all 1751
imp 2123 2124
imp 2122 2125
all 2126
all 2127
imp 1171 1286
imp 705 2129
all 2130
all 2131
all 2132
+ 127 17
= 59 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 400
imp 399 2139
all 2140
imp 2141 1179
imp 1179 2141
imp 2143 89
imp 2142 2144
imp 2145 89
all 2146
all 2147
imp 983 440
all 2149
all 2150
imp 2151 1059
imp 2152 89
imp 2153 89
imp 386 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 983 568
all 2163
all 2164
imp 2165 1059
imp 2166 89
imp 2167 89
imp 386 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
+ 506 500
= 184 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 568
all 2182
all 2183
+ 255 127
s 2185
+ 2186 1
+ 500 142
s 2188
* 2189 5
s 2190
= 2187 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 2185
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
imp 2184 2205
imp 2206 89
imp 2207 89
imp 386 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2176 2216
all 2217
all 2218
imp 2162 2219
all 2220
all 2221
* 255 391
= 184 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 519
all 2228
all 2229
* 127 142
s 2231
+ 2232 1
* 127 255
s 2234
* 2235 5
s 2236
= 2233 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 2231
= 17 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
imp 2250 89
imp 2230 2251
imp 2252 89
imp 2253 89
imp 386 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
all 2262
imp 2162 2263
all 2264
all 2265
* 506 391
= 184 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 519
all 2272
all 2273
* 500 142
s 2275
+ 2276 1
* 500 255
s 2278
* 2279 5
s 2280
= 2277 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 2275
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2294 89
imp 2274 2295
imp 2296 89
imp 2297 89
imp 386 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
+ 127 142
s 2307
+ 2308 1
= 2309 2281
imp 2310 89
all 2311
imp 2312 89
+ 2286 2307
= 17 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 2321 89
imp 2274 2322
imp 2323 89
imp 2324 89
imp 386 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
* 555 506
= 184 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 568
all 2339
all 2340
+ 142 255
s 2342
+ 2343 1
* 391 500
s 2345
* 2346 5
s 2347
= 2344 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 2342
= 17 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
imp 2361 89
imp 2341 2362
imp 2363 89
imp 2364 89
imp 386 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
= 444 2348
imp 2374 89
all 2375
imp 2376 89
+ 2353 127
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 89
imp 2341 2386
imp 2387 89
imp 2388 89
imp 386 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
+ 5 17
= 2398 1
imp 2397 2399
imp 2373 2400
= 184 1672
imp 2402 89
all 2403
imp 2404 89
imp 2405 1888
all 2406
all 2407
s 2267
* 2409 5
s 2410
= 254 2411
imp 2412 89
all 2413
imp 2414 89
* 1 2411
+ 2416 142
= 17 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2415 2422
imp 2423 89
imp 2424 89
imp 2408 2425
imp 2426 89
imp 2427 89
imp 386 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
= 444 2411
imp 2437 89
all 2438
imp 2439 89
+ 2416 127
= 17 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2440 2446
imp 2447 89
imp 2448 89
imp 2408 2449
imp 2450 89
imp 2451 89
imp 386 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 119
imp 2436 2461
all 2462
= 59 1831
imp 2464 89
all 2465
imp 2466 89
imp 2467 401
all 2468
imp 2469 421
imp 2469 89
imp 2471 435
imp 2472 89
imp 2470 2473
imp 2474 89
imp 322 2475
imp 554 2476
all 2477
all 2478
imp 2479 638
imp 2480 89
imp 2481 89
imp 386 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2479 587
imp 2491 89
imp 2492 89
imp 386 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 119
imp 2490 2502
all 2503
all 2504
hyp
spec 654 17 2506
spec 2505 757 2507
spec 2463 13 2508
spec 2401 163 2509
imp 554 519
all 2511
all 2512
imp 2513 638
imp 2514 89
imp 2515 89
imp 386 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
= 59 2334
imp 2525 89
all 2526
imp 2527 89
imp 2528 401
all 2529
imp 2530 421
imp 2530 89
imp 2532 435
imp 2533 89
imp 2531 2534
imp 2535 89
imp 322 2536
imp 2271 2537
all 2538
all 2539
= 444 2281
imp 2541 89
all 2542
imp 2543 89
+ 2286 127
= 17 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2544 2550
imp 2551 89
imp 2552 89
imp 2540 2553
imp 2554 89
imp 2555 89
imp 386 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2338 1685
all 2565
all 2566
= 254 2348
imp 2568 89
all 2569
imp 2570 89
+ 2353 142
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 2579 89
imp 2567 2580
imp 2581 89
imp 2582 89
imp 386 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 1830 568
all 2592
all 2593
= 444 1850
imp 2595 89
all 2596
imp 2597 89
+ 1855 127
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2598 2604
imp 2605 89
imp 2606 89
imp 2594 2607
imp 2608 89
imp 2609 89
imp 386 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
= 1723 2348
imp 2619 89
all 2620
imp 2621 89
+ 2353 1721
= 17 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2622 2628
imp 2629 89
imp 2630 89
imp 2341 2631
imp 2632 89
imp 2633 89
imp 386 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2618 2642
imp 2591 2643
imp 2405 1845
all 2645
all 2646
imp 2647 2425
imp 2648 89
imp 2649 89
imp 386 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
= 184 555
imp 2659 89
all 2660
imp 2661 89
imp 2662 1888
all 2663
all 2664
* 1115 5
s 2666
= 444 2667
imp 2668 89
all 2669
imp 2670 89
* 1 2667
+ 2672 127
= 17 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2671 2678
imp 2679 89
imp 2680 89
imp 2665 2681
imp 2682 89
imp 2683 89
imp 386 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
= 1723 2411
imp 2693 89
all 2694
imp 2695 89
+ 2416 1721
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 2704 89
imp 2408 2705
imp 2706 89
imp 2707 89
imp 386 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2692 2716
imp 2658 2717
all 2718
* 1831 391
= 184 2720
imp 2721 89
all 2722
imp 2723 89
v n12
* 2725 1831
= 59 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 401
all 2731
imp 2732 421
imp 2732 89
imp 2734 435
imp 2735 89
imp 2733 2736
imp 2737 89
imp 322 2738
imp 2724 2739
all 2740
all 2741
* 555 255
s 2743
* 2744 5
s 2745
= 254 2746
imp 2747 89
all 2748
imp 2749 89
* 1 2746
+ 2751 142
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2750 2757
imp 2758 89
imp 2759 89
imp 2742 2760
imp 2761 89
imp 2762 89
imp 386 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2724 2476
all 2772
all 2773
= 1723 2746
imp 2775 89
all 2776
imp 2777 89
+ 2751 1721
= 17 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2778 2784
imp 2785 89
imp 2786 89
imp 2774 2787
imp 2788 89
imp 2789 89
imp 386 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2501 2798
imp 2771 2799
all 2800
all 2801
imp 1369 89
= 1653 142
imp 2804 89
all 2805
imp 2806 89
= 1 142
imp 1658 2808
imp 602 2809
all 2810
imp 2811 89
imp 2807 2812
imp 2813 89
= 1653 255
imp 2815 89
all 2816
imp 2817 89
= 1 255
imp 1658 2819
imp 659 2820
all 2821
imp 2822 89
imp 2818 2823
imp 2824 89
= 1311 5
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
* 2725 391
= 184 2831
imp 2832 89
all 2833
imp 2834 89
v n13
* 2836 555
= 59 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 401
all 2842
imp 2843 421
imp 2843 89
imp 2845 435
imp 2846 89
imp 2844 2847
imp 2848 89
imp 322 2849
imp 2835 2850
all 2851
all 2852
* 1671 255
s 2854
* 2855 5
s 2856
= 254 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 142
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
imp 2870 89
imp 2853 2871
imp 2872 89
imp 2873 89
imp 386 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2835 568
all 2883
all 2884
= 1723 2857
imp 2886 89
all 2887
imp 2888 89
+ 2862 1721
= 17 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 2897 89
imp 2885 2898
imp 2899 89
imp 2900 89
imp 386 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 598 2909
imp 2882 2910
all 2911
all 2912
all 2913
imp 2830 2914
imp 2825 2915
spec 2127 127 2506
spec 2916 17 2917
mp 2814 2918 2506
mp 2803 2919 2506
spec 2802 17 2920
spec 2719 1 2921
spec 2644 5 2922
mp 2564 2923 2506
mp 2524 2924 2506
mp 2333 2510 2925
* 255 506
= 184 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 568
all 2932
all 2933
+ 2235 1
* 127 500
s 2936
* 2937 5
s 2938
= 2935 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 2234
= 17 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 89
imp 2934 2953
imp 2954 89
imp 2955 89
imp 386 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
* 255 555
= 184 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 1888
all 2970
all 2971
* 127 391
s 2973
* 2974 5
s 2975
= 2233 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 2231
= 17 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2989 89
imp 2972 2990
imp 2991 89
imp 2992 89
imp 386 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
all 3001
imp 2618 3002
spec 2265 17 2506
spec 3003 5 3004
mp 2524 3005 2506
spec 2964 127 3006
mp 2306 2926 3007
intro 3008
intro 3009
intro 3010
intro 3011
gen 3012
gen 3013
gen 3014
gen 3015
intro 3016
* 256 391
= 184 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 519
all 3023
all 3024
+ 338 1
* 784 5
s 3027
= 3026 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 337
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
imp 3041 89
imp 3025 3042
imp 3043 89
imp 3044 89
imp 386 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 2262 3053
all 3054
* 0 500
= 184 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 440
all 3061
all 3062
* 0 127
s 3064
+ 3065 1
* 0 142
s 3067
* 3068 5
s 3069
= 3066 3070
imp 3071 89
all 3072
imp 3073 89
* 1 3070
+ 3075 3064
= 17 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3074 3081
imp 3082 89
imp 3083 89
imp 3063 3084
imp 3085 89
imp 3086 89
imp 386 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
ind 2262
imp 888 519
all 3097
all 3098
+ 3068 1
* 276 5
s 3101
= 3100 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 3067
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
imp 3115 89
imp 3099 3116
imp 3117 89
imp 3118 89
imp 386 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
* 0 5
* 0 17
= 1 3129
spec 49 5 2506
refl 3128
law 3132
subst 3130 3128 0 3131 3133
imp 390 519
all 3135
all 3136
imp 3137 457
imp 3138 89
imp 3139 89
imp 386 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
= 1 3128
spec 49 1 2506
refl 48
law 3151
subst 3149 48 0 3150 3152
spec 683 5 2506
subst 3148 0 48 3153 3154
subst 3127 0 3128 3134 3155
mp 3095 3096 3156
imp 888 568
all 3158
all 3159
* 253 255
s 3161
+ 3162 1
= 3163 3102
imp 3164 89
all 3165
imp 3166 89
+ 3107 3161
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
imp 3175 89
imp 3160 3176
imp 3177 89
imp 3178 89
imp 386 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
* 1 17
+ 17 3188
* 208 17
* 5 127
+ 127 3191
= 3192 1
+ 3188 17
* 6 127
= 1 3195
= 3195 1
* 371 17
+ 51 5
* 3199 127
= 3200 1
+ 1 127
= 128 3202
spec 15 17 2506
spec 3203 3188 3204
* 51 17
+ 3206 3188
* 51 127
+ 3208 3191
+ 1 3191
= 3209 3210
spec 56 17 2506
refl 3207
law 3213
subst 3211 3206 17 3212 3214
* 3199 1
+ 55 59
= 3216 3217
all 3218
spec 80 51 2506
spec 3219 1 3220
spec 3218 17 3221
subst 3201 3207 3189 3215 3222
subst 3201 3189 3194 3205 3223
* 1 127
= 3195 3225
= 6 1
+ 1 51
spec 15 1 2506
spec 14 51 3229
+ 5 51
= 1 3231
= 3231 1
+ 1 0
s 3234
+ 5 0
s 3236
= 3237 208
add0 1
law 3239
refl 3235
law 3241
subst 3238 3234 1 3240 3242
addS 1 0
law 3244
subst 3233 3235 208 3243 3245
refl 3228
law 3247
subst 3232 3228 208 3246 3248
subst 3227 3228 371 3230 3249
refl 3190
law 3251
subst 3226 208 371 3250 3252
subst 3197 3198 3194 3224 3253
subst 3196 3190 3194 3254 3252
subst 3193 3194 3190 3255 3205
* 500 506
+ 506 3257
= 184 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 568
all 3263
all 3264
* 142 500
+ 500 3266
s 3267
* 3268 5
s 3269
= 444 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 127
= 17 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
imp 3283 89
imp 3265 3284
imp 3285 89
imp 3286 89
imp 386 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
+ 5 64
* 208 5
* 5 17
+ 17 3298
= 3299 1
+ 64 5
* 6 17
= 1 3302
= 3302 1
* 371 5
* 3199 17
= 3306 1
= 25 42
spec 15 5 2506
spec 3308 64 3309
+ 372 64
+ 3206 3298
+ 1 3298
= 3312 3313
spec 56 5 2506
refl 3311
law 3316
subst 3314 372 5 3315 3317
spec 3218 5 3221
subst 3307 3311 3296 3318 3319
subst 3307 3296 3301 3310 3320
= 3302 3188
refl 3297
law 3323
subst 3322 208 371 3250 3324
subst 3304 3305 3301 3321 3325
subst 3303 3297 3301 3326 3324
subst 3300 3301 3297 3327 3310
= 184 3257
imp 3329 89
all 3330
imp 3331 89
imp 3332 568
all 3333
all 3334
s 3266
* 3336 5
s 3337
= 444 3338
imp 3339 89
all 3340
imp 3341 89
* 1 3338
+ 3343 127
= 17 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3342 3349
imp 3350 89
imp 3351 89
imp 3335 3352
imp 3353 89
imp 3354 89
imp 386 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
= 2187 3270
imp 3364 89
all 3365
imp 3366 89
+ 3275 2185
= 17 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
imp 3375 89
imp 3265 3376
imp 3377 89
imp 3378 89
imp 386 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3363 3387
imp 983 1888
all 3389
all 3390
imp 3391 1059
imp 3392 89
imp 3393 89
imp 386 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
+ 555 500
= 184 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 1888
all 3408
all 3409
+ 500 127
s 3411
+ 3412 1
+ 391 142
s 3414
* 3415 5
s 3416
= 3413 3417
imp 3418 89
all 3419
imp 3420 89
* 1 3417
+ 3422 3411
= 17 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3421 3428
imp 3429 89
imp 3430 89
imp 3410 3431
imp 3432 89
imp 3433 89
imp 386 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3402 3442
all 3443
imp 983 2476
all 3445
all 3446
imp 3447 1059
imp 3448 89
imp 3449 89
imp 386 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
+ 1671 500
= 184 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 2476
all 3464
all 3465
+ 506 142
s 3467
* 3468 5
s 3469
= 2187 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 2185
= 17 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
imp 3483 89
imp 3466 3484
imp 3485 89
imp 3486 89
imp 386 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3458 3495
all 3496
all 3497
imp 2618 3498
spec 2221 17 2506
spec 3499 5 3500
mp 2524 3501 2506
spec 3444 3188 3502
spec 3388 64 3503
mp 2262 3504 2506
subst 3295 3296 3297 3328 3505
subst 3187 3189 3190 3256 3506
intro 3507
gen 3508
mp 3055 3157 3509
intro 3510
gen 3511
gen 3512
mp 2266 3017 3513
intro 3514
imp 505 568
all 3516
all 3517
imp 3518 539
imp 3519 89
imp 3520 89
imp 386 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
+ 506 501
= 184 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 568
all 3535
all 3536
+ 500 253
s 3538
* 3539 5
s 3540
= 2187 3541
imp 3542 89
all 3543
imp 3544 89
* 1 3541
+ 3546 2185
= 17 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3545 3552
imp 3553 89
imp 3554 89
imp 3537 3555
imp 3556 89
imp 3557 89
imp 386 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3529 3566
all 3567
imp 2218 3568
all 3569
+ 391 0
= 184 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 519
all 3576
all 3577
+ 255 0
s 3579
* 3580 5
s 3581
= 1723 3582
imp 3583 89
all 3584
imp 3585 89
* 1 3582
+ 3587 1721
= 17 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
imp 3595 89
imp 3578 3596
imp 3597 89
imp 3598 89
imp 386 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3148 3607
all 3608
ind 2218
+ 506 0
= 184 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 568
all 3616
all 3617
+ 500 0
s 3619
* 3620 5
s 3621
= 2187 3622
imp 3623 89
all 3624
imp 3625 89
* 1 3622
+ 3627 2185
= 17 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
imp 3635 89
imp 3618 3636
imp 3637 89
imp 3638 89
imp 386 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3137 672
imp 3648 89
imp 3649 89
imp 386 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 390 568
all 3659
all 3660
imp 3661 672
imp 3662 89
imp 3663 89
imp 386 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3661 457
imp 3673 89
imp 3674 89
imp 386 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
= 0 1
imp 3683 3684
imp 3672 3685
imp 390 1888
all 3687
all 3688
= 254 373
imp 3690 89
all 3691
imp 3692 89
+ 378 142
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3693 3699
imp 3700 89
imp 3701 89
imp 3689 3702
imp 3703 89
imp 3704 89
imp 386 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3689 457
imp 3714 89
imp 3715 89
imp 386 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 119
imp 3713 3725
all 3726
spec 2505 0 2507
spec 3727 0 3728
spec 3686 1 3729
spec 683 17 2506
mp 3658 3730 3731
mp 3148 3732 2506
+ 3580 1
= 3734 3102
imp 3735 89
all 3736
imp 3737 89
+ 3107 3579
= 17 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3738 3744
imp 3745 89
imp 3746 89
imp 3160 3747
imp 3748 89
imp 3749 89
imp 386 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
+ 17 0
+ 127 0
= 1 3760
add0 17
law 3762
refl 3759
law 3764
subst 3761 3759 17 3763 3765
= 1 3759
add0 5
law 3768
refl 3236
law 3770
subst 3767 3236 5 3769 3771
subst 2618 5 3236 3772 2506
subst 3758 17 3759 3766 3773
subst 3647 0 1 3733 3774
intro 3775
gen 3776
mp 3609 3610 3777
imp 1902 89
all 3779
imp 3458 89
all 3781
imp 3782 89
spec 1113 127 2506
spec 3783 5 3784
+ 555 1115
= 184 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 1888
all 3791
all 3792
+ 2189 1
+ 391 256
s 3795
* 3796 5
s 3797
= 3794 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 2188
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 3793 3812
imp 3813 89
imp 3814 89
imp 386 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
+ 555 391
= 184 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 1888
all 3829
all 3830
+ 391 255
s 3832
* 3833 5
s 3834
= 3413 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 3411
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
imp 3848 89
imp 3831 3849
imp 3850 89
imp 3851 89
imp 386 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 659 607
all 3861
imp 3862 89
+ 1671 1934
= 184 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 2476
all 3869
all 3870
+ 391 127
s 3872
+ 3873 1
s 3530
* 3875 5
s 3876
= 3874 3877
imp 3878 89
all 3879
imp 3880 89
* 1 3877
+ 3882 3872
= 17 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3881 3888
imp 3889 89
imp 3890 89
imp 3871 3891
imp 3892 89
imp 3893 89
imp 386 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3862 209
imp 3863 119
imp 3904 89
imp 3903 3905
imp 1119 1888
all 3907
all 3908
= 254 1125
imp 3910 89
all 3911
imp 3912 89
+ 1130 142
= 17 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3913 3919
imp 3920 89
imp 3921 89
imp 3909 3922
imp 3923 89
imp 3924 89
imp 386 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 1830 2476
all 3934
all 3935
imp 3936 1864
imp 3937 89
imp 3938 89
imp 386 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 1938 2476
all 3948
all 3949
imp 3950 2062
imp 3951 89
imp 3952 89
imp 386 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 602 400
imp 395 3962
all 3963
imp 3964 1151
imp 3964 89
imp 3966 1153
imp 3967 89
imp 3965 3968
imp 3969 89
imp 3961 3970
imp 3947 3971
= 59 2725
imp 3973 89
all 3974
imp 3975 89
imp 3976 401
all 3977
imp 3978 421
imp 3978 89
imp 3980 435
imp 3981 89
imp 3979 3982
imp 3983 89
imp 322 3984
imp 2662 3985
all 3986
all 3987
= 254 2667
imp 3989 89
all 3990
imp 3991 89
+ 2672 142
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3992 3998
imp 3999 89
imp 4000 89
imp 3988 4001
imp 4002 89
imp 4003 89
imp 386 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
s 555
= 184 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 3985
all 4018
all 4019
s 1115
* 4021 5
s 4022
= 444 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 127
= 17 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
imp 4036 89
imp 4020 4037
imp 4038 89
imp 4039 89
imp 386 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 659 400
imp 510 4049
all 4050
imp 4051 1151
imp 4051 89
imp 4053 1153
imp 4054 89
imp 4052 4055
imp 4056 89
imp 4048 4057
imp 4012 4058
all 4059
= 59 2836
imp 4061 89
all 4062
imp 4063 89
imp 4064 401
all 4065
imp 4066 421
imp 4066 89
imp 4068 435
imp 4069 89
imp 4067 4070
imp 4071 89
imp 322 4072
imp 554 4073
all 4074
all 4075
imp 4076 638
imp 4077 89
imp 4078 89
imp 386 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 1119 4073
all 4088
all 4089
imp 4090 1139
imp 4091 89
imp 4092 89
imp 386 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 559 607
all 4102
imp 4103 1151
imp 4103 89
imp 4105 1153
imp 4106 89
imp 4104 4107
imp 4108 89
imp 4101 4109
imp 4087 4110
all 4111
all 4112
spec 1162 142 2506
spec 4113 17 4114
spec 4060 1 4115
spec 3972 5 4116
mp 1902 4117 2506
mp 3933 4118 2506
mp 3904 2506 2506
intro 4120
intro 4121
mp 3906 4119 4122
intro 4123
dne 4124
mp 3863 4125 2506
refl 5
law 4127
subst 1242 5 1 4126 4128
imp 888 2476
all 4130
all 4131
+ 3415 1
= 4133 3102
imp 4134 89
all 4135
imp 4136 89
+ 3107 3414
= 17 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4137 4143
imp 4144 89
imp 4145 89
imp 4132 4146
imp 4147 89
imp 4148 89
imp 386 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
s 148
+ 142 183
= 2186 1
+ 17 142
+ 51 4161
+ 255 276
= 1 4163
= 4163 1
+ 51 17
+ 142 4166
+ 51 127
+ 255 4168
= 4169 1
+ 51 148
+ 51 2185
= 4172 371
+ 255 1
+ 1 255
= 4174 4175
spec 15 142 2506
spec 4176 17 4177
refl 4171
law 4179
subst 4173 148 4161 4178 4180
+ 255 371
+ 51 4174
= 4182 4183
+ 500 8
+ 500 1
+ 5 4186
= 4185 4187
all 4188
spec 34 142 2506
spec 4189 51 4190
spec 4184 17 4191
subst 4170 4171 4162 4181 4192
= 4163 4174
= 276 1
+ 17 51
spec 3203 51 3204
+ 127 51
= 1 4198
= 4198 1
s 3759
s 3760
= 4202 208
refl 4201
law 4204
subst 4203 3759 17 3763 4205
addS 17 0
law 4207
subst 4200 4201 183 4206 4208
refl 4196
law 4210
subst 4199 4196 183 4209 4211
subst 4195 4196 4166 4197 4212
refl 4159
law 4214
subst 4194 183 4166 4213 4215
subst 4165 4167 4162 4193 4216
subst 4164 4159 4162 4217 4215
+ 4161 51
+ 127 255
+ 4220 51
= 4221 1
+ 51 142
+ 17 4223
+ 127 371
+ 51 128
= 4225 4226
+ 142 8
+ 5 143
= 4228 4229
all 4230
spec 34 17 2506
spec 4231 51 4232
spec 4227 142 4233
+ 142 51
+ 17 4235
+ 255 51
+ 127 4237
= 4238 128
spec 4176 51 4177
refl 4236
law 4241
subst 4239 4235 4223 4240 4242
+ 4220 1
+ 127 4174
= 4244 4245
+ 142 5
+ 4247 1
= 4248 4228
all 4249
spec 23 17 2506
spec 4250 142 4251
spec 4246 51 4252
subst 4222 4236 4224 4243 4253
subst 4222 4224 4162 4234 4254
s 4161
= 1 4221
+ 4161 0
s 4258
+ 4220 0
s 4260
= 4261 208
add0 4161
law 4263
refl 4259
law 4265
subst 4262 4258 4161 4264 4266
addS 4161 0
law 4268
subst 4222 4259 4256 4267 4269
refl 4219
law 4271
subst 4257 4219 4256 4270 4272
= 2186 208
refl 4158
law 4275
subst 4274 148 4161 4178 4276
subst 4160 4256 4219 4273 4277
subst 4160 4219 4162 4255 4278
subst 4160 4162 4159 4218 4279
+ 1671 506
s 4281
= 184 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 2476
all 4287
all 4288
s 2177
s 4290
* 4291 5
s 4292
= 444 4293
imp 4294 89
all 4295
imp 4296 89
* 1 4293
+ 4298 127
= 17 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 4297 4304
imp 4305 89
imp 4306 89
imp 4289 4307
imp 4308 89
imp 4309 89
imp 386 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
refl 128
law 4319
= 59 2188
imp 4321 89
all 4322
imp 4323 89
imp 4324 400
imp 659 4325
all 4326
imp 4327 89
= 184 4281
imp 4329 89
all 4330
imp 4331 89
imp 4332 2476
all 4333
all 4334
* 4290 5
s 4336
= 444 4337
imp 4338 89
all 4339
imp 4340 89
* 1 4337
+ 4342 127
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4341 4348
imp 4349 89
imp 4350 89
imp 4335 4351
imp 4352 89
imp 4353 89
imp 386 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
= 59 3832
imp 4363 89
all 4364
imp 4365 89
imp 4366 400
imp 395 4367
all 4368
imp 4369 89
imp 4370 4318
imp 4362 4371
imp 983 3985
all 4373
all 4374
imp 4375 1059
imp 4376 89
imp 4377 89
imp 386 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 505 3985
all 4387
all 4388
imp 4389 539
imp 4390 89
imp 4391 89
imp 386 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 514 4400
imp 4386 4401
all 4402
spec 1077 142 2506
spec 4403 148 4404
spec 4372 128 4405
mp 3860 4406 2506
imp 4327 3862
imp 3862 4327
imp 4409 89
imp 4408 4410
+ 391 17
= 59 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 400
imp 395 4417
all 4418
imp 395 1177
all 4420
imp 4419 4421
imp 4421 4419
imp 4423 89
imp 4422 4424
imp 4425 89
spec 2147 142 2506
spec 4426 17 4427
mp 4408 2506 2506
intro 4429
intro 4430
mp 4411 4428 4431
intro 4432
dne 4433
mp 4327 4434 2506
mp 3862 2506 4435
intro 4436
mp 4328 4407 4437
subst 4318 128 128 4320 4438
subst 4157 4158 4159 4280 4439
subst 3902 1 5 4129 4440
mp 3823 2506 4441
intro 4442
mp 3903 2506 2506
intro 4444
intro 4445
mp 3906 4119 4446
intro 4447
dne 4448
mp 3862 4449 2506
subst 1242 5 208 4450 4128
+ 391 253
s 4452
+ 4453 1
= 4454 3102
imp 4455 89
all 4456
imp 4457 89
+ 3107 4452
= 17 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4458 4464
imp 4465 89
imp 4466 89
imp 4132 4467
imp 4468 89
imp 4469 89
imp 386 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
s 128
+ 127 208
s 4247
= 4481 1
+ 51 3202
+ 142 6
= 1 4484
= 4484 1
+ 142 3199
= 4487 1
+ 51 4247
= 4489 371
+ 1 142
= 143 4491
spec 15 127 2506
spec 4492 1 4493
refl 4226
law 4495
subst 4490 128 3202 4494 4496
+ 142 371
+ 51 143
= 4498 4499
+ 255 8
+ 5 4174
= 4501 4502
all 4503
spec 34 127 2506
spec 4504 51 4505
spec 4500 1 4506
subst 4488 4226 4483 4497 4507
= 4484 143
refl 4480
law 4510
subst 4509 208 371 3250 4511
subst 4486 4225 4483 4508 4512
subst 4485 4480 4483 4513 4511
+ 3202 51
+ 5 142
+ 4516 51
= 4517 1
+ 1 4168
+ 5 371
+ 51 8
= 4520 4521
spec 34 1 2506
spec 33 51 4523
spec 4522 127 4524
+ 1 4198
+ 5 4235
= 4527 8
spec 4492 51 4493
refl 4526
law 4530
subst 4528 4198 4168 4529 4531
+ 4516 1
= 4533 4229
spec 23 1 2506
spec 22 127 4535
spec 4534 51 4536
subst 4518 4526 4519 4532 4537
subst 4518 4519 4483 4525 4538
s 3202
= 1 4517
+ 3202 0
s 4542
+ 4516 0
s 4544
= 4545 208
add0 3202
law 4547
refl 4543
law 4549
subst 4546 4542 3202 4548 4550
addS 3202 0
law 4552
subst 4518 4543 4540 4551 4553
refl 4515
law 4555
subst 4541 4515 4540 4554 4556
= 4481 208
refl 4479
law 4559
subst 4558 128 3202 4494 4560
subst 4482 4540 4515 4557 4561
subst 4482 4515 4483 4539 4562
subst 4482 4483 4480 4514 4563
= 1080 4293
imp 4565 89
all 4566
imp 4567 89
+ 4298 276
= 17 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4568 4574
imp 4575 89
imp 4576 89
imp 4289 4577
imp 4578 89
imp 4579 89
imp 386 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4369 4588
imp 4362 4589
imp 4389 1093
imp 4591 89
imp 4592 89
imp 386 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 512 4601
imp 4386 4602
all 4603
spec 1108 142 2506
spec 4604 148 4605
spec 4590 128 4606
mp 3860 4607 2506
mp 4409 2506 2506
intro 4609
intro 4610
mp 4411 4428 4611
intro 4612
dne 4613
mp 3862 4614 2506
mp 4327 4608 4615
subst 4318 4479 4480 4564 4616
subst 4478 4158 4159 4280 4617
subst 3902 208 5 4451 4618
mp 3823 2506 4619
intro 4620
mp 3863 4443 4621
intro 4622
dne 4623
intro 4624
imp 3936 2607
imp 4626 89
imp 4627 89
imp 386 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
= 3874 4337
imp 4637 89
all 4638
imp 4639 89
+ 4342 3872
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4640 4646
imp 4647 89
imp 4648 89
imp 4335 4649
imp 4650 89
imp 4651 89
imp 386 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4636 4660
spec 4661 1 2506
mp 1902 4662 2506
mp 3860 4625 4663
mp 3823 2506 4664
intro 4665
gen 4666
mp 3780 3785 4667
intro 4668
dne 4669
intro 4670
gen 4671
intro 4672
gen 4673
mp 3570 3778 4674
intro 4675
gen 4676
gen 4677
mp 2222 3515 4678
intro 4679
= 59 1721
imp 4681 89
all 4682
imp 4683 89
imp 4684 400
imp 606 4685
spec 4686 1 2506
mp 399 4687 2506
= 70 142
imp 4689 89
all 4690
imp 4691 89
= 70 4247
imp 4693 89
all 4694
imp 4695 89
imp 1167 4696
imp 4692 4697
spec 2132 1 2506
spec 2131 17 4699
spec 4698 5 4700
mp 399 4701 2506
mp 731 4702 2506
mp 2138 4688 4703
intro 4704
intro 4705
gen 4706
intro 4707
mp 2142 2506 4708
spec 1071 1 2506
mp 399 4710 2506
imp 4696 1167
imp 4692 4712
spec 1290 1 2506
spec 1289 17 4714
spec 4713 5 4715
mp 399 4716 2506
mp 2138 4717 2506
mp 731 4711 4718
intro 4719
intro 4720
gen 4721
intro 4722
mp 2143 4709 4723
intro 4724
gen 4725
gen 4726
mp 2148 4680 4727
intro 4728
= 1344 2134
imp 4730 89
all 4731
imp 4732 89
= 1344 17
imp 4734 89
all 4735
= 1311 1721
imp 4737 89
all 4738
imp 4739 89
* 142 8
= 4741 2134
spec 4738 8 2506
* 255 18
= 4744 1
+ 1342 1344
* 255 17
+ 4747 1309
= 4748 1
= 1310 143
refl 1354
law 4751
subst 4750 1344 17 2506 4752
+ 1 1309
= 4748 4754
refl 4746
law 4756
subst 4755 1342 127 2506 4757
subst 4749 1354 2134 4753 4758
* 255 25
+ 4747 1311
= 4760 4761
* 500 8
* 500 5
* 500 1
+ 4764 4765
= 4763 4766
all 4767
spec 74 142 2506
spec 4768 5 4769
spec 4762 1 4770
subst 4745 4746 2134 4759 4771
mp 4742 4743 4772
intro 4773
mp 4740 2506 4774
intro 4775
gen 4776
mp 4736 2506 4777
intro 4778
dne 4779
mp 4733 2506 4780
intro 4781
gen 4782
mp 704 2506 4783
intro 4784
dne 4785
intro 4786
intro 4787
gen 4788
gen 4789
gen 4790
mp 2133 4729 4791
intro 4792
* 555 1115
= 184 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 1685
all 4799
all 4800
* 391 256
s 4802
* 4803 5
s 4804
= 254 4805
imp 4806 89
all 4807
imp 4808 89
* 1 4805
+ 4810 142
= 17 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4809 4816
imp 4817 89
imp 4818 89
imp 4801 4819
imp 4820 89
imp 4821 89
imp 386 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4798 568
all 4831
all 4832
= 1723 4805
imp 4834 89
all 4835
imp 4836 89
+ 4810 1721
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 89
imp 4833 4846
imp 4847 89
imp 4848 89
imp 386 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 1150 4857
imp 4830 4858
all 4859
all 4860
imp 1751 4861
all 4862
* 506 0
= 184 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 2537
all 4869
all 4870
* 500 0
s 4872
* 4873 5
s 4874
= 254 4875
imp 4876 89
all 4877
imp 4878 89
* 1 4875
+ 4880 142
= 17 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4879 4886
imp 4887 89
imp 4888 89
imp 4871 4889
imp 4890 89
imp 4891 89
imp 386 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4868 519
all 4901
all 4902
= 1723 4875
imp 4904 89
all 4905
imp 4906 89
+ 4880 1721
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4907 4913
imp 4914 89
imp 4915 89
imp 4903 4916
imp 4917 89
imp 4918 89
imp 386 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 3148 4927
imp 4900 4928
all 4929
all 4930
ind 1751
imp 554 1685
all 4933
all 4934
imp 4935 638
imp 4936 89
imp 4937 89
imp 386 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
= 1723 573
imp 4947 89
all 4948
imp 4949 89
+ 578 1721
= 17 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4958 89
imp 571 4959
imp 4960 89
imp 4961 89
imp 386 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 3683 4970
imp 4946 4971
all 4972
all 4973
* 5 0
* 17 0
= 1 4976
mul0 5
law 4978
refl 4975
law 4980
subst 4977 4975 0 4979 4981
= 1 18
= 13 5
imp 390 2537
all 4985
all 4986
imp 4987 3702
imp 4988 89
imp 4989 89
imp 386 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 390 1685
all 4999
all 5000
imp 5001 457
imp 5002 89
imp 5003 89
imp 386 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 206
spec 470 757 2506
spec 5013 5 5014
mp 4998 5015 2506
subst 1242 5 0 5016 4128
spec 3 1 2506
subst 4984 0 5 5017 5018
refl 8
law 5020
subst 4983 8 1 5019 5021
subst 3683 1 8 5022 2506
intro 5023
intro 5024
gen 5025
gen 5026
subst 4974 0 4975 4982 5027
mp 4931 4932 5028
= 127 208
imp 5030 89
all 5031
spec 213 17 2506
= 0 17
imp 3684 89
imp 692 5035
spec 204 0 2506
spec 5036 17 5037
= 371 1652
imp 5039 89
all 5040
imp 5041 89
= 1653 5
imp 5043 89
all 5044
imp 5045 89
imp 5046 692
imp 5042 5047
imp 123 692
imp 688 5049
all 5050
spec 140 51 2506
spec 5051 1652 5052
spec 5048 17 5053
spec 117 51 2506
mp 5042 5054 5055
mp 1657 2506 2506
intro 5057
intro 5058
mp 1663 2506 5059
intro 5060
dne 5061
mp 1657 5056 5062
mp 874 5038 5063
refl 17
law 5065
subst 1222 17 0 2506 5066
mp 5034 5064 5067
intro 5068
mp 1542 5033 5069
* 1671 1934
= 184 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 1845
all 5076
all 5077
* 506 501
s 5079
* 5080 5
s 5081
= 254 5082
imp 5083 89
all 5084
imp 5085 89
* 1 5082
+ 5087 142
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5086 5093
imp 5094 89
imp 5095 89
imp 5078 5096
imp 5097 89
imp 5098 89
imp 386 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5075 1888
all 5108
all 5109
= 1723 5082
imp 5111 89
all 5112
imp 5113 89
+ 5087 1721
= 17 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 5122 89
imp 5110 5123
imp 5124 89
imp 5125 89
imp 386 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 2073 5134
imp 5107 5135
all 5136
all 5137
imp 554 2739
all 5139
all 5140
imp 5141 638
imp 5142 89
imp 5143 89
imp 386 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 4017 2476
all 5153
all 5154
imp 5155 4037
imp 5156 89
imp 5157 89
imp 386 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 2479 4959
imp 5167 89
imp 5168 89
imp 386 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5166 5177
imp 5152 5178
all 5179
all 5180
+ 163 208
* 127 6
+ 3188 6
* 1 183
= 5184 5185
refl 127
law 5187
subst 2808 127 208 2506 5188
+ 3302 6
= 5190 1
+ 1 3301
+ 51 5192
* 208 6
* 6 183
= 1 5195
= 5195 1
* 371 3199
* 3199 4166
= 5199 1
+ 1 64
+ 3199 5201
+ 5 3298
+ 4166 5203
= 5204 1
+ 5 5201
+ 51 5206
+ 17 5203
+ 51 5208
= 5209 371
= 5208 1
+ 1 3296
+ 5 3299
= 5213 8
refl 5212
law 5215
subst 5214 3296 3301 3310 5216
+ 127 8
+ 5 128
= 5218 5219
all 5220
spec 34 5 2506
spec 5221 1 5222
spec 32 64 5223
subst 5211 5212 5192 5217 5224
refl 5207
law 5226
subst 5210 5206 5192 5225 5227
+ 4166 1
+ 51 25
= 5229 5230
+ 3199 1
= 5232 4521
all 5233
spec 23 51 2506
spec 5234 5 5235
spec 5231 5201 5236
subst 5205 5207 5193 5228 5237
* 51 3199
* 1 3199
+ 5239 5240
* 51 4166
* 5 4166
+ 5242 5243
= 5244 1
+ 3199 5240
+ 4166 5243
= 5247 5229
= 5243 1
+ 52 64
* 5 51
+ 5251 3298
= 5252 3313
spec 53 1 2506
refl 5250
law 5255
subst 5253 52 1 5254 5256
* 5 371
+ 5251 59
= 5258 5259
spec 74 1 2506
spec 73 51 5261
spec 5260 5 5262
subst 5249 5250 5201 5257 5263
refl 5246
law 5265
subst 5248 5240 5201 5264 5266
+ 1 5243
= 5244 5268
= 5242 1
* 51 51
+ 5271 372
+ 5271 3206
= 5273 1
+ 51 372
+ 51 3206
= 5276 371
refl 5275
law 5278
subst 5277 372 5 3315 5279
+ 1 3206
= 5273 5281
spec 56 51 2506
refl 5272
law 5284
subst 5282 5271 51 5283 5285
subst 5274 5275 3199 5280 5286
* 51 371
+ 5271 55
= 5288 5289
* 51 8
+ 372 55
= 5291 5292
all 5293
spec 74 51 2506
spec 5294 51 5295
spec 5290 5 5296
subst 5270 5272 3199 5287 5297
refl 5241
law 5299
subst 5269 5239 3199 5298 5300
subst 5245 5246 5202 5267 5301
spec 3218 3199 3221
subst 5200 5241 5202 5302 5303
subst 5200 5202 5193 5238 5304
* 371 6
* 3199 183
= 5307 3216
= 183 1
spec 3308 51 3309
= 1 4196
= 4196 1
= 4201 208
refl 3237
law 5314
subst 5313 3236 5 3769 5315
addS 5 0
law 5317
subst 5312 3237 6 5316 5318
refl 3231
law 5320
subst 5311 3231 6 5319 5321
subst 5309 3231 3199 5310 5322
refl 5306
law 5324
subst 5308 6 3199 5323 5325
= 5195 5185
refl 5194
law 5328
subst 5327 208 371 3250 5329
subst 5197 5306 5198 5326 5330
subst 5197 5198 5193 5305 5331
subst 5196 5194 5193 5332 5329
+ 3301 371
+ 3298 17
+ 5335 3199
= 5336 1
+ 51 13
+ 64 5338
+ 51 2398
+ 3298 5340
= 5341 1
+ 64 13
+ 51 5343
+ 3298 2398
+ 51 5345
= 5346 371
+ 3298 8
+ 3298 1
+ 5 5349
= 5348 5350
+ 1575 8
+ 1575 1
+ 5 5353
= 5352 5354
all 5355
spec 34 64 2506
spec 5356 1 5357
spec 5351 5 5358
refl 5344
law 5360
subst 5347 5343 5192 5359 5361
+ 3298 371
+ 51 5349
= 5363 5364
spec 5356 51 5357
spec 5365 13 5366
subst 5342 5344 5193 5362 5367
+ 64 4520
+ 17 3199
+ 3298 5370
= 5371 5349
= 5370 1
+ 51 18
= 5374 371
spec 3308 1 3309
refl 4521
law 5377
subst 5375 8 13 5376 5378
+ 17 371
= 5380 5230
spec 5221 51 5222
spec 5381 1 5382
subst 5373 4521 5338 5379 5383
refl 5369
law 5385
subst 5372 4520 5338 5384 5386
+ 5335 1
+ 3298 25
= 5388 5389
+ 1575 5
+ 5391 1
= 5392 5352
all 5393
spec 23 64 2506
spec 5394 5 5395
spec 5390 371 5396
subst 5337 5369 5339 5387 5397
subst 5337 5339 5193 5368 5398
+ 3301 208
+ 5335 6
= 5401 5388
refl 5400
law 5403
subst 5402 208 371 3250 5404
+ 1 6
= 5190 5406
+ 3297 208
refl 5408
law 5409
subst 5407 3297 3301 3326 5410
subst 5191 5400 5334 5405 5411
subst 5191 5334 5193 5399 5412
subst 5191 5193 5194 5333 5413
subst 5186 208 127 5189 5414
* 1831 555
+ 5416 1115
= 184 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 2739
all 5422
all 5423
+ 1666 256
s 5425
* 5426 5
s 5427
= 254 5428
imp 5429 89
all 5430
imp 5431 89
* 1 5428
+ 5433 142
= 17 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 5432 5439
imp 5440 89
imp 5441 89
imp 5424 5442
imp 5443 89
imp 5444 89
imp 386 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5421 2476
all 5454
all 5455
= 1723 5428
imp 5457 89
all 5458
imp 5459 89
+ 5433 1721
= 17 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
imp 5468 89
imp 5456 5469
imp 5470 89
imp 5471 89
imp 386 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5166 5480
imp 5453 5481
all 5482
all 5483
imp 1447 5484
= 184 2011
imp 5486 89
all 5487
imp 5488 89
imp 5489 1845
all 5490
all 5491
s 2020
* 5493 5
s 5494
= 254 5495
imp 5496 89
all 5497
imp 5498 89
* 1 5495
+ 5500 142
= 17 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5499 5506
imp 5507 89
imp 5508 89
imp 5492 5509
imp 5510 89
imp 5511 89
imp 386 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 1905 2607
imp 5521 89
imp 5522 89
imp 386 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5489 1888
all 5532
all 5533
= 1723 5495
imp 5535 89
all 5536
imp 5537 89
+ 5500 1721
= 17 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5538 5544
imp 5545 89
imp 5546 89
imp 5534 5547
imp 5548 89
imp 5549 89
imp 386 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5531 5558
imp 5520 5559
all 5560
all 5561
= 1311 142
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
= 7 500
imp 5568 89
all 5569
imp 5570 89
* 2725 506
+ 5572 1115
= 184 5573
imp 5574 89
all 5575
imp 5576 89
* 2836 2725
= 59 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 401
all 5583
imp 5584 421
imp 5584 89
imp 5586 435
imp 5587 89
imp 5585 5588
imp 5589 89
imp 322 5590
imp 5577 5591
all 5592
all 5593
* 1671 500
+ 5595 256
s 5596
* 5597 5
s 5598
= 254 5599
imp 5600 89
all 5601
imp 5602 89
* 1 5599
+ 5604 142
= 17 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5603 5610
imp 5611 89
imp 5612 89
imp 5594 5613
imp 5614 89
imp 5615 89
imp 386 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 1938 3985
all 5625
all 5626
imp 5627 2062
imp 5628 89
imp 5629 89
imp 386 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5577 3985
all 5639
all 5640
= 1723 5599
imp 5642 89
all 5643
imp 5644 89
+ 5604 1721
= 17 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5645 5651
imp 5652 89
imp 5653 89
imp 5641 5654
imp 5655 89
imp 5656 89
imp 386 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5638 5665
imp 5624 5666
all 5667
all 5668
imp 5571 5669
all 5670
imp 2802 5671
imp 5567 5672
imp 2825 5673
= 1653 500
imp 5675 89
all 5676
imp 5677 89
= 1 500
imp 1658 5679
imp 395 5680
all 5681
imp 5682 89
imp 5678 5683
imp 5684 89
= 4765 17
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
= 7 391
imp 5691 89
all 5692
imp 5693 89
* 2836 506
+ 5695 1115
= 184 5696
imp 5697 89
all 5698
imp 5699 89
v n14
* 5701 1671
= 59 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 401
all 5707
imp 5708 421
imp 5708 89
imp 5710 435
imp 5711 89
imp 5709 5712
imp 5713 89
imp 322 5714
imp 5700 5715
all 5716
all 5717
* 1831 500
+ 5719 256
s 5720
* 5721 5
s 5722
= 254 5723
imp 5724 89
all 5725
imp 5726 89
* 1 5723
+ 5728 142
= 17 5729
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 5727 5734
imp 5735 89
imp 5736 89
imp 5718 5737
imp 5738 89
imp 5739 89
imp 386 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5700 1888
all 5749
all 5750
= 1723 5723
imp 5752 89
all 5753
imp 5754 89
+ 5728 1721
= 17 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5755 5761
imp 5762 89
imp 5763 89
imp 5751 5764
imp 5765 89
imp 5766 89
imp 386 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 2073 5775
imp 5748 5776
all 5777
all 5778
imp 5694 5779
all 5780
imp 2913 5781
imp 5690 5782
imp 5685 5783
all 5784
spec 2111 127 2506
spec 5785 17 5786
spec 5674 5 5787
mp 2814 5788 2506
mp 2803 5789 2506
mp 5562 5790 2506
spec 5485 1 5791
= 208 127
imp 3227 201
spec 125 208 2506
spec 5794 127 5795
mp 5793 5796 5189
mp 1406 5792 5797
subst 5181 5182 5183 5415 5798
mp 5138 2506 5799
intro 5800
gen 5801
mp 5032 5070 5802
intro 5803
dne 5804
intro 5805
gen 5806
mp 4863 5029 5807
intro 5808
intro 5809
gen 5810
gen 5811
mp 2128 4793 5812
intro 5813
= 405 142
imp 5815 89
all 5816
imp 5817 89
+ 2011 4021
= 184 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 1845
all 5824
all 5825
+ 2020 1123
s 5827
* 5828 5
s 5829
= 254 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 142
= 17 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
imp 5843 89
imp 5826 5844
imp 5845 89
imp 5846 89
imp 386 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5823 1888
all 5856
all 5857
= 1723 5830
imp 5859 89
all 5860
imp 5861 89
+ 5835 1721
= 17 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5862 5868
imp 5869 89
imp 5870 89
imp 5858 5871
imp 5872 89
imp 5873 89
imp 386 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 2073 5882
imp 5855 5883
all 5884
all 5885
imp 5818 5886
imp 2105 5887
all 5888
+ 1666 51
= 184 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 1685
all 5895
all 5896
+ 1689 51
s 5898
* 5899 5
s 5900
= 254 5901
imp 5902 89
all 5903
imp 5904 89
* 1 5901
+ 5906 142
= 17 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5905 5912
imp 5913 89
imp 5914 89
imp 5897 5915
imp 5916 89
imp 5917 89
imp 386 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5894 568
all 5927
all 5928
= 1723 5901
imp 5930 89
all 5931
imp 5932 89
+ 5906 1721
= 17 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5933 5939
imp 5940 89
imp 5941 89
imp 5929 5942
imp 5943 89
imp 5944 89
imp 386 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 1150 5953
imp 5926 5954
all 5955
all 5956
imp 874 5957
ind 2105
imp 554 1845
all 5960
all 5961
imp 5962 638
imp 5963 89
imp 5964 89
imp 386 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 1891 4959
imp 5974 89
imp 5975 89
imp 386 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 2073 5984
imp 5973 5985
all 5986
all 5987
+ 70 51
s 163
= 5990 1
+ 51 3188
+ 163 51
= 1 5993
= 5993 1
+ 3188 51
+ 3191 1
= 5997 3210
spec 15 3188 2506
spec 5998 51 5999
= 5993 3228
= 701 3225
spec 66 17 2506
spec 6002 1 6003
refl 5989
law 6005
subst 6001 70 3188 6004 6006
subst 5995 5996 5992 6000 6007
subst 5994 5989 5992 6008 6006
s 3188
+ 3191 51
= 1 6011
= 6011 1
+ 3188 0
s 6014
+ 3191 0
s 6016
= 6017 208
add0 3188
law 6019
refl 6015
law 6021
subst 6018 6014 3188 6020 6022
addS 3188 0
law 6024
subst 6013 6015 6010 6023 6025
refl 5996
law 6027
subst 6012 5996 6010 6026 6028
= 5990 208
refl 802
law 6031
subst 6030 70 3188 6004 6032
subst 5991 6010 5996 6029 6033
subst 5991 5996 5992 6000 6034
subst 5991 5992 5989 6009 6035
* 1671 391
= 184 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 1845
all 6042
all 6043
* 506 255
s 6045
* 6046 5
s 6047
= 254 6048
imp 6049 89
all 6050
imp 6051 89
* 1 6048
+ 6053 142
= 17 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
imp 6061 89
imp 6044 6062
imp 6063 89
imp 6064 89
imp 386 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6041 1888
all 6074
all 6075
= 1723 6048
imp 6077 89
all 6078
imp 6079 89
+ 6053 1721
= 17 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6080 6086
imp 6087 89
imp 6088 89
imp 6076 6089
imp 6090 89
imp 6091 89
imp 386 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 1902 6100
imp 6073 6101
all 6102
all 6103
s 6037
= 184 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 1845
all 6110
all 6111
s 6046
* 6113 5
s 6114
= 254 6115
imp 6116 89
all 6117
imp 6118 89
* 1 6115
+ 6120 142
= 17 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6119 6126
imp 6127 89
imp 6128 89
imp 6112 6129
imp 6130 89
imp 6131 89
imp 386 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 3909 1139
imp 6141 89
imp 6142 89
imp 386 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6109 1888
all 6152
all 6153
= 1723 6115
imp 6155 89
all 6156
imp 6157 89
+ 6120 1721
= 17 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
imp 6166 89
imp 6154 6167
imp 6168 89
imp 6169 89
imp 386 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6151 6178
imp 6140 6179
all 6180
all 6181
imp 6104 6182
imp 2803 6183
imp 2814 6184
= 1311 17
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
* 2725 555
= 59 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 401
all 6196
imp 6197 421
imp 6197 89
imp 6199 435
imp 6200 89
imp 6198 6201
imp 6202 89
imp 322 6203
imp 2724 6204
all 6205
all 6206
imp 6207 2760
imp 6208 89
imp 6209 89
imp 386 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 2724 568
all 6219
all 6220
imp 6221 2787
imp 6222 89
imp 6223 89
imp 386 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 598 6232
imp 6218 6233
all 6234
all 6235
s 2720
= 184 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 6204
all 6242
all 6243
s 2744
* 6245 5
s 6246
= 254 6247
imp 6248 89
all 6249
imp 6250 89
* 1 6247
+ 6252 142
= 17 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6251 6258
imp 6259 89
imp 6260 89
imp 6244 6261
imp 6262 89
imp 6263 89
imp 386 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6241 568
all 6273
all 6274
= 1723 6247
imp 6276 89
all 6277
imp 6278 89
+ 6252 1721
= 17 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6279 6285
imp 6286 89
imp 6287 89
imp 6275 6288
imp 6289 89
imp 6290 89
imp 386 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 1150 6299
imp 6272 6300
all 6301
all 6302
imp 6236 6303
imp 6190 6304
imp 2825 6305
all 6306
spec 1823 17 2506
spec 6307 5 6308
spec 6185 1 6309
mp 1664 6310 2506
mp 1665 6311 2506
mp 1751 6312 2506
subst 5988 802 5989 6036 6313
intro 6314
mp 5958 5959 6315
s 5182
s 208
+ 163 6318
+ 161 6
s 6320
= 6321 1
+ 51 3210
+ 51 6323
+ 161 404
= 1 6325
= 6325 1
+ 51 371
+ 3191 6328
+ 51 3199
+ 1570 6330
= 6331 1
+ 3191 371
+ 51 6333
+ 1570 3199
+ 51 6335
= 6336 371
= 6335 1
+ 51 5997
+ 1570 5
+ 51 6340
= 6341 371
+ 1570 1
+ 1 1570
= 6343 6344
spec 15 3191 2506
spec 6345 1 6346
refl 6339
law 6348
subst 6342 5997 3210 6347 6349
+ 1570 371
+ 51 6343
= 6351 6352
+ 2234 8
+ 2234 1
+ 5 6355
= 6354 6356
all 6357
spec 34 3191 2506
spec 6358 51 6359
spec 6353 1 6360
subst 6338 6339 6323 6350 6361
refl 6334
law 6363
subst 6337 6333 6323 6362 6364
spec 6353 371 6360
subst 6332 6334 6324 6365 6366
+ 3191 6318
+ 1570 404
= 6369 6343
= 404 1
+ 371 51
+ 3199 51
= 6373 1
+ 51 3228
+ 51 3231
= 6376 371
refl 6375
law 6378
subst 6377 3228 371 3230 6379
spec 5234 1 5235
spec 5233 51 6381
subst 6374 6375 6328 6380 6382
s 371
= 1 6373
+ 371 0
s 6386
+ 3199 0
s 6388
= 6389 208
add0 371
law 6391
refl 6387
law 6393
subst 6390 6386 371 6392 6394
addS 371 0
law 6396
subst 6374 6387 6384 6395 6397
refl 6372
law 6399
subst 6385 6372 6384 6398 6400
= 404 208
refl 6318
law 6403
subst 6402 208 371 3250 6404
subst 6371 6384 6372 6401 6405
subst 6371 6372 6328 6383 6406
refl 6368
law 6408
subst 6370 6318 6328 6407 6409
+ 1 404
= 6325 6411
* 1 142
= 1344 6413
spec 66 127 2506
spec 6414 5 6415
refl 6319
law 6417
subst 6412 163 3191 6416 6418
subst 6327 6368 6329 6410 6419
subst 6327 6329 6324 6367 6420
subst 6326 6319 6324 6421 6418
+ 6323 51
+ 5 1570
+ 51 6424
+ 6425 51
= 6426 1
+ 3210 51
+ 51 6428
+ 6424 51
+ 51 6430
= 6431 371
= 6430 1
+ 51 3191
+ 1 6434
spec 4522 3191 4524
+ 1 6011
+ 1570 51
+ 5 6438
= 6439 8
spec 6345 51 6346
refl 6437
law 6442
subst 6440 6011 6434 6441 6443
+ 6424 1
+ 5 6343
= 6445 6446
spec 22 3191 4535
spec 6447 51 6448
subst 6433 6437 6435 6444 6449
subst 6433 6435 6323 6436 6450
refl 6429
law 6452
subst 6432 6428 6323 6451 6453
+ 6425 1
+ 51 6445
= 6455 6456
spec 5234 3210 5235
spec 6457 51 6458
subst 6427 6429 6324 6454 6459
s 6323
= 1 6426
+ 6323 0
s 6463
+ 6425 0
s 6465
= 6466 208
add0 6323
law 6468
refl 6464
law 6470
subst 6467 6463 6323 6469 6471
addS 6323 0
law 6473
subst 6427 6464 6461 6472 6474
refl 6423
law 6476
subst 6462 6423 6461 6475 6477
= 6321 208
= 6320 1
+ 3191 208
+ 1570 6
= 6482 6343
refl 6481
law 6484
subst 6483 208 371 3250 6485
= 6320 5406
refl 5182
law 6488
subst 6487 163 3191 6416 6489
subst 6480 6481 6333 6486 6490
subst 6480 6333 6323 6362 6491
refl 6317
law 6493
subst 6479 5182 6323 6492 6494
subst 6322 6461 6423 6478 6495
subst 6322 6423 6324 6460 6496
subst 6322 6324 6319 6422 6497
* 255 127
+ 6499 183
= 59 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 400
imp 602 6505
all 6506
+ 2275 276
= 59 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 400
imp 659 6513
all 6514
+ 5416 1934
= 184 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 2739
all 6521
all 6522
+ 1666 501
s 6524
* 6525 5
s 6526
= 254 6527
imp 6528 89
all 6529
imp 6530 89
* 1 6527
+ 6532 142
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6531 6538
imp 6539 89
imp 6540 89
imp 6523 6541
imp 6542 89
imp 6543 89
imp 386 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6520 2476
all 6553
all 6554
= 1723 6527
imp 6556 89
all 6557
imp 6558 89
+ 6532 1721
= 17 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6559 6565
imp 6566 89
imp 6567 89
imp 6555 6568
imp 6569 89
imp 6570 89
imp 386 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 2501 6579
imp 6552 6580
all 6581
all 6582
s 6516
= 184 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 2739
all 6589
all 6590
s 6525
* 6592 5
s 6593
= 254 6594
imp 6595 89
all 6596
imp 6597 89
* 1 6594
+ 6599 142
= 17 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6598 6605
imp 6606 89
imp 6607 89
imp 6591 6608
imp 6609 89
imp 6610 89
imp 386 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6588 2476
all 6620
all 6621
= 1723 6594
imp 6623 89
all 6624
imp 6625 89
+ 6599 1721
= 17 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6626 6632
imp 6633 89
imp 6634 89
imp 6622 6635
imp 6636 89
imp 6637 89
imp 386 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 2501 6646
imp 6619 6647
all 6648
all 6649
imp 6583 6650
imp 6515 6651
imp 1830 5591
all 6653
all 6654
imp 6655 1864
imp 6656 89
imp 6657 89
imp 386 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 554 3985
all 6667
all 6668
imp 6669 587
imp 6670 89
imp 6671 89
imp 386 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 1830 3985
all 6681
all 6682
imp 6683 1918
imp 6684 89
imp 6685 89
imp 386 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6680 6694
imp 6666 6695
all 6696
all 6697
imp 1938 5591
all 6699
all 6700
imp 6701 1958
imp 6702 89
imp 6703 89
imp 386 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 5627 1985
imp 6713 89
imp 6714 89
imp 386 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6680 6723
imp 6712 6724
all 6725
all 6726
imp 6698 6727
imp 403 6728
all 6729
imp 1830 5715
all 6731
all 6732
imp 6733 1864
imp 6734 89
imp 6735 89
imp 386 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 1930
all 6745
all 6746
imp 1938 5715
all 6748
all 6749
imp 6750 1958
imp 6751 89
imp 6752 89
imp 386 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 1997
all 6762
all 6763
imp 6747 6764
imp 512 6765
all 6766
all 6767
spec 2005 127 2506
spec 6768 17 6769
spec 6730 5182 6770
spec 6652 6 6771
= 1311 6500
imp 6773 89
all 6774
imp 6775 89
+ 406 1
= 6777 183
imp 6778 89
all 6779
imp 6780 89
spec 196 6 2506
= 4174 183
imp 6783 89
all 6784
imp 6785 89
= 6777 255
imp 6787 89
all 6788
imp 6789 89
= 1080 500
imp 6791 89
all 6792
imp 6793 89
= 4186 5
imp 6795 89
all 6796
imp 6797 89
= 1080 5
imp 6799 89
all 6800
imp 6801 89
imp 6798 6802
imp 6794 6803
+ 523 1
= 6805 17
imp 6806 89
all 6807
imp 6808 89
= 6805 5
imp 6810 89
all 6811
imp 6812 89
imp 123 6813
imp 6809 6814
all 6815
spec 140 404 2506
spec 6816 142 6817
spec 6804 6 6818
mp 6790 6819 2506
= 6 0
imp 6821 89
= 1311 183
imp 6823 89
all 6824
imp 6825 89
= 4765 5
imp 6827 89
all 6828
imp 6829 89
imp 207 6798
imp 6830 6831
spec 2009 142 2506
spec 6832 6 6833
= 1311 6499
imp 6835 89
all 6836
imp 6837 89
= 4765 2275
imp 6839 89
all 6840
imp 6841 89
+ 2275 5
= 4765 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 6830
imp 6842 6848
* 391 1
= 6850 17
imp 6851 89
all 6852
imp 6853 89
= 6850 18
imp 6855 89
all 6856
imp 6857 89
= 6850 5
imp 6859 89
all 6860
imp 6861 89
imp 6858 6862
imp 6854 6863
all 6864
spec 1290 142 2506
spec 6865 161 6866
spec 6849 6 6867
= 161 161
spec 6836 17 2506
refl 161
law 6871
mp 6869 6870 6872
intro 6873
mp 6838 6868 6874
mp 6776 6875 2506
mp 6826 6834 6876
nz 5
law 6878
mp 6822 6877 6879
mp 6786 6820 6880
mp 6781 6782 6881
intro 6882
mp 2822 2506 2506
intro 6884
intro 6885
mp 2824 2506 6886
intro 6887
dne 6888
spec 2821 1 6889
mp 602 6890 2506
mp 1658 6891 2506
subst 6512 1 142 6892 2506
mp 6776 6883 6893
intro 6894
dne 6895
intro 6896
intro 6897
gen 6898
mp 6507 6772 6899
= 7 404
imp 6901 89
all 6902
imp 6903 89
= 184 406
imp 6905 89
all 6906
imp 6907 89
= 6777 5
imp 6909 89
all 6910
imp 6911 89
imp 6912 201
imp 6908 6913
= 444 17
imp 6915 89
all 6916
imp 6917 89
= 444 5
imp 6919 89
all 6920
imp 6921 89
imp 123 6922
imp 6918 6923
all 6924
spec 140 208 2506
spec 6925 6318 6926
spec 6914 127 6927
spec 190 1 2506
spec 189 208 6929
spec 117 1 2506
mp 117 6930 6931
mp 6904 6928 6932
mp 5818 6933 2506
mp 1406 2506 6934
mp 2104 6900 6935
subst 5181 6317 6319 6498 6936
intro 6937
intro 6938
gen 6939
mp 5889 6316 6940
intro 6941
intro 6942
intro 6943
gen 6944
gen 6945
gen 6946
mp 2112 5814 6947
intro 6948
+ 163 1
= 6950 17
imp 6951 89
all 6952
imp 6953 89
= 128 163
imp 6955 89
all 6956
imp 6957 89
= 143 161
imp 6959 89
all 6960
imp 6961 89
= 162 5
imp 6963 89
all 6964
imp 6965 89
imp 6966 936
imp 6962 6967
= 4174 17
imp 6969 89
all 6970
imp 6971 89
= 4174 5
imp 6973 89
all 6974
imp 6975 89
imp 123 6976
imp 6972 6977
all 6978
spec 140 17 2506
spec 6979 70 6980
spec 6968 5 6981
= 143 1342
imp 6983 89
all 6984
imp 6985 89
imp 692 6986
spec 722 17 2506
spec 6987 1 6988
imp 5035 692
imp 112 6990
spec 225 0 2506
spec 6991 1 6992
spec 112 1 2506
mp 112 6993 6994
refl 0
law 6996
subst 206 0 1 2506 6997
mp 206 2506 6998
intro 6999
mp 5035 6995 7000
mp 692 6989 7001
mp 6958 6982 7002
= 163 1
imp 7004 6966
spec 125 70 2506
spec 7005 5 7006
mp 1164 7007 2506
mp 6954 7003 7008
intro 7009
mul0 17
law 7011
= 163 701
refl 70
law 7014
subst 7013 1 0 2506 7015
subst 7004 4976 0 7012 7016
= 1 163
subst 7018 70 5 2506 7015
subst 1454 70 0 7017 7019
mp 1241 2506 7020
intro 7021
mp 207 7010 7022
mp 132 2506 7023
intro 7024
gen 7025
mp 1166 2506 7026
intro 7027
dne 7028
intro 7029
intro 7030
gen 7031
gen 7032
mp 2010 6949 7033
intro 7034
imp 2662 2739
all 7036
all 7037
imp 7038 2681
imp 7039 89
imp 7040 89
imp 386 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 983 5591
all 7052
all 7053
imp 7054 1059
imp 7055 89
imp 7056 89
imp 386 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
* 255 142
spec 1113 7069 2506
spec 7068 127 7070
+ 255 142
s 7072
+ 7073 1
= 7074 4023
imp 7075 89
all 7076
imp 7077 89
+ 4028 7072
= 17 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 89
imp 5155 7087
imp 7088 89
imp 7089 89
imp 386 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 2662 2476
all 7099
all 7100
= 2309 2667
imp 7102 89
all 7103
imp 7104 89
+ 2672 2307
= 17 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7105 7111
imp 7112 89
imp 7113 89
imp 7101 7114
imp 7115 89
imp 7116 89
imp 386 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 395 4049
all 7126
imp 7127 89
s 1671
= 184 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 3985
all 7134
all 7135
s 1934
* 7137 5
s 7138
= 444 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 127
= 17 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
imp 7152 89
imp 7136 7153
imp 7154 89
imp 7155 89
imp 386 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
= 2398 42
= 59 2267
imp 7166 89
all 7167
imp 7168 89
imp 7169 4049
all 7170
imp 7171 89
= 17 208
imp 7171 7173
imp 7172 1454
imp 7175 89
imp 7174 7176
imp 4017 2739
all 7178
all 7179
+ 256 1
= 7181 4023
imp 7182 89
all 7183
imp 7184 89
+ 4028 255
= 17 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7185 7191
imp 7192 89
imp 7193 89
imp 7180 7194
imp 7195 89
imp 7196 89
imp 386 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
= 184 1671
imp 7206 89
all 7207
imp 7208 89
imp 7209 5591
all 7210
all 7211
* 1934 5
s 7213
= 254 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 142
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7227 89
imp 7212 7228
imp 7229 89
imp 7230 89
imp 386 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7133 5591
all 7240
all 7241
imp 7242 7153
imp 7243 89
imp 7244 89
imp 386 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 395 400
imp 2528 7254
all 7255
imp 7256 1151
imp 7256 89
imp 7258 1153
imp 7259 89
imp 7257 7260
imp 7261 89
imp 7253 7262
imp 7239 7263
= 184 1831
imp 7265 89
all 7266
imp 7267 89
* 5701 2836
= 59 7269
imp 7270 89
all 7271
imp 7272 89
imp 7273 401
all 7274
imp 7275 421
imp 7275 89
imp 7277 435
imp 7278 89
imp 7276 7279
imp 7280 89
imp 322 7281
imp 7268 7282
all 7283
all 7284
* 4013 5
s 7286
= 254 7287
imp 7288 89
all 7289
imp 7290 89
* 1 7287
+ 7292 142
= 17 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
imp 7300 89
imp 7285 7301
imp 7302 89
imp 7303 89
imp 386 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
s 1831
= 184 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 7282
all 7318
all 7319
s 4013
* 7321 5
s 7322
= 444 7323
imp 7324 89
all 7325
imp 7326 89
* 1 7323
+ 7328 127
= 17 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7327 7334
imp 7335 89
imp 7336 89
imp 7320 7337
imp 7338 89
imp 7339 89
imp 386 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 510 400
imp 1676 7349
all 7350
imp 7351 1151
imp 7351 89
imp 7353 1153
imp 7354 89
imp 7352 7355
imp 7356 89
imp 7348 7357
imp 7312 7358
all 7359
v n15
* 7361 5701
= 59 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 401
all 7367
imp 7368 421
imp 7368 89
imp 7370 435
imp 7371 89
imp 7369 7372
imp 7373 89
imp 322 7374
imp 554 7375
all 7376
all 7377
imp 7378 638
imp 7379 89
imp 7380 89
imp 386 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 1119 7375
all 7390
all 7391
imp 7392 1139
imp 7393 89
imp 7394 89
imp 386 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 1836 607
all 7404
imp 7405 1151
imp 7405 89
imp 7407 1153
imp 7408 89
imp 7406 7409
imp 7410 89
imp 7403 7411
imp 7389 7412
all 7413
all 7414
spec 1162 2278 2506
spec 7415 142 7416
spec 7360 1 7417
spec 7264 17 7418
mp 7049 7419 2506
mp 7205 7420 2506
mp 7175 2506 2506
intro 7422
intro 7423
mp 7177 7421 7424
intro 7425
dne 7426
= 4765 2345
imp 7428 89
all 7429
imp 7430 89
= 6850 2267
imp 7432 89
all 7433
imp 7434 89
imp 2528 1177
all 7436
imp 510 1177
all 7438
imp 7437 7439
imp 7435 7440
* 506 1
= 7442 17
imp 7443 89
all 7444
imp 7445 89
imp 559 1177
all 7447
imp 1179 7448
imp 7446 7449
all 7450
spec 1185 255 2506
spec 7451 2278 7452
spec 7441 142 7453
* 255 500
= 7455 2278
spec 7429 500 2506
= 1 2345
* 1 391
= 6850 7459
spec 66 500 2506
spec 7460 255 7461
refl 2278
law 7463
subst 7458 2278 7455 7462 7464
mp 7456 7457 7465
intro 7466
mp 7431 7454 7467
mp 7171 7468 2506
mp 7127 2506 7469
intro 7470
mp 7172 7427 7471
subst 1222 17 1 7472 5066
refl 13
law 7474
subst 7165 1 17 7473 7475
imp 7209 3985
all 7477
all 7478
= 444 7214
imp 7480 89
all 7481
imp 7482 89
+ 7219 127
= 17 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 7483 7489
imp 7490 89
imp 7491 89
imp 7479 7492
imp 7493 89
imp 7494 89
imp 386 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 510 7254
all 7504
imp 7505 89
imp 7506 7164
imp 7503 7507
imp 983 4073
all 7509
all 7510
imp 7511 1059
imp 7512 89
imp 7513 89
imp 386 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 505 4073
all 7523
all 7524
imp 7525 539
imp 7526 89
imp 7527 89
imp 386 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 563 7536
imp 7522 7537
all 7538
spec 1077 255 2506
spec 7539 142 7540
spec 7508 13 7541
mp 7125 7542 2506
mp 7128 7543 2506
subst 7164 13 18 7476 7544
mp 7098 2506 7545
intro 7546
s 13
s 2398
= 7549 42
mp 7174 2506 2506
intro 7551
intro 7552
mp 7177 7421 7553
intro 7554
dne 7555
imp 4051 7128
imp 7557 89
imp 7171 7558
imp 7558 7171
imp 7560 89
imp 7559 7561
imp 7439 89
imp 7448 7563
imp 7564 89
imp 7437 7565
imp 7565 7437
imp 7567 89
imp 7566 7568
imp 7569 89
* 1671 127
= 59 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 1177
all 7576
imp 1879 1177
all 7578
imp 7579 1641
imp 7580 89
imp 7577 7581
imp 7581 7577
imp 7583 89
imp 7582 7584
imp 7585 89
all 7586
spec 1650 500 2506
spec 7587 255 7588
spec 7570 142 7589
mp 7560 2506 2506
intro 7591
intro 7592
mp 7562 7590 7593
intro 7594
dne 7595
mp 4051 2506 2506
mp 7127 7597 2506
intro 7598
mp 7558 7596 7599
mp 7171 7556 7600
subst 1222 17 208 7601 5066
= 7549 1
+ 208 5
+ 6 17
= 1 7605
= 7605 1
+ 371 5
spec 5233 5 6381
= 7605 42
refl 7604
law 7611
subst 7610 208 371 3250 7612
subst 7607 7608 5338 7609 7613
subst 7606 7604 5338 7614 7612
+ 13 51
+ 2398 51
= 7617 1
+ 1 3199
spec 4522 5 4524
+ 1 3231
+ 5 4196
= 7622 8
refl 7621
law 7624
subst 7623 3231 3199 5310 7625
+ 2398 1
= 7627 31
spec 22 5 4535
spec 7628 51 7629
subst 7618 7621 7619 7626 7630
subst 7618 7619 5338 7620 7631
= 1 7617
+ 13 0
s 7634
+ 2398 0
s 7636
= 7637 208
add0 13
law 7639
refl 7635
law 7641
subst 7638 7634 13 7640 7642
addS 13 0
law 7644
subst 7618 7635 7548 7643 7645
refl 7616
law 7647
subst 7633 7616 7548 7646 7648
subst 7603 7616 5338 7632 7649
subst 7603 5338 7604 7615 7650
subst 7550 208 17 7602 7651
= 1080 7139
imp 7653 89
all 7654
imp 7655 89
+ 7144 276
= 17 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7656 7662
imp 7663 89
imp 7664 89
imp 7136 7665
imp 7666 89
imp 7667 89
imp 386 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7505 7676
imp 7503 7677
imp 7525 1093
imp 7679 89
imp 7680 89
imp 386 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 561 7689
imp 7522 7690
all 7691
spec 1108 255 2506
spec 7692 142 7693
spec 7678 13 7694
mp 7125 7695 2506
mp 7127 7696 2506
subst 7164 7548 18 7652 7697
mp 7098 2506 7698
intro 7699
mp 7128 7547 7700
intro 7701
dne 7702
intro 7703
imp 3988 2681
imp 7705 89
imp 7706 89
imp 386 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
= 1723 7214
imp 7716 89
all 7717
imp 7718 89
+ 7219 1721
= 17 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7719 7725
imp 7726 89
imp 7727 89
imp 7479 7728
imp 7729 89
imp 7730 89
imp 386 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7715 7739
imp 7239 7740
imp 7209 4073
all 7742
all 7743
imp 7744 7492
imp 7745 89
imp 7746 89
imp 386 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7268 4073
all 7756
all 7757
= 1723 7287
imp 7759 89
all 7760
imp 7761 89
+ 7292 1721
= 17 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7762 7768
imp 7769 89
imp 7770 89
imp 7758 7771
imp 7772 89
imp 7773 89
imp 386 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7755 7782
imp 7312 7783
all 7784
spec 7785 1 2506
spec 7741 5 7786
mp 7049 7787 2506
mp 3947 7788 2506
mp 7125 7704 7789
mp 7098 2506 7790
intro 7791
gen 7792
mp 7051 7071 7793
intro 7794
dne 7795
intro 7796
intro 7797
gen 7798
gen 7799
intro 7800
intro 7801
gen 7802
gen 7803
gen 7804
gen 7805
mp 2006 7035 7806
intro 7807
= 444 5495
imp 7809 89
all 7810
imp 7811 89
+ 5500 127
= 17 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7812 7818
imp 7819 89
imp 7820 89
imp 5492 7821
imp 7822 89
imp 7823 89
imp 386 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 983 2739
all 7835
all 7836
imp 7837 1059
imp 7838 89
imp 7839 89
imp 386 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
spec 1113 1438 2506
spec 7851 161 7852
s 2011
= 184 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 1888
all 7859
all 7860
s 5493
* 7862 5
s 7863
= 7074 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 7072
= 17 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
imp 7877 89
imp 7861 7878
imp 7879 89
imp 7880 89
imp 386 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7101 2681
imp 7890 89
imp 7891 89
imp 386 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 4386 89
all 7903
imp 7904 89
spec 1113 142 2506
spec 7905 127 7906
s 5416
= 184 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 2476
all 7913
all 7914
+ 500 255
s 7916
+ 7917 1
s 1752
* 7919 5
s 7920
= 7918 7921
imp 7922 89
all 7923
imp 7924 89
* 1 7921
+ 7926 7916
= 17 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7925 7932
imp 7933 89
imp 7934 89
imp 7915 7935
imp 7936 89
imp 7937 89
imp 386 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
= 184 5416
imp 7947 89
all 7948
imp 7949 89
imp 7950 2476
all 7951
all 7952
* 1752 5
s 7954
= 1723 7955
imp 7956 89
all 7957
imp 7958 89
* 1 7955
+ 7960 1721
= 17 7961
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7959 7966
imp 7967 89
imp 7968 89
imp 7953 7969
imp 7970 89
imp 7971 89
imp 386 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
* 2725 1671
s 7981
= 184 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 3985
all 7987
all 7988
s 7854
* 7990 5
s 7991
= 444 7992
imp 7993 89
all 7994
imp 7995 89
* 1 7992
+ 7997 127
= 17 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 7996 8003
imp 8004 89
imp 8005 89
imp 7989 8006
imp 8007 89
imp 8008 89
imp 386 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
= 18 3202
= 59 2020
imp 8019 89
all 8020
imp 8021 89
imp 8022 400
imp 7169 8023
all 8024
imp 8025 89
= 127 6
imp 8025 8027
imp 8026 1453
imp 8029 89
imp 8028 8030
imp 7912 2739
all 8032
all 8033
+ 501 1
= 8035 7921
imp 8036 89
all 8037
imp 8038 89
+ 7926 500
= 17 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8039 8045
imp 8046 89
imp 8047 89
imp 8034 8048
imp 8049 89
imp 8050 89
imp 386 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 7950 2739
all 8060
all 8061
= 254 7955
imp 8063 89
all 8064
imp 8065 89
+ 7960 142
= 17 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8066 8072
imp 8073 89
imp 8074 89
imp 8062 8075
imp 8076 89
imp 8077 89
imp 386 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
= 184 7981
imp 8087 89
all 8088
imp 8089 89
imp 8090 5591
all 8091
all 8092
* 7854 5
s 8094
= 7181 8095
imp 8096 89
all 8097
imp 8098 89
* 1 8095
+ 8100 255
= 17 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8099 8106
imp 8107 89
imp 8108 89
imp 8093 8109
imp 8110 89
imp 8111 89
imp 386 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 7986 5591
all 8121
all 8122
imp 8123 8006
imp 8124 89
imp 8125 89
imp 386 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
= 59 1666
imp 8135 89
all 8136
imp 8137 89
imp 8138 400
imp 2528 8139
all 8140
= 1 183
imp 8141 8142
imp 8141 89
imp 8144 1242
imp 8145 89
imp 8143 8146
imp 8147 89
imp 8134 8148
imp 8120 8149
* 2836 1831
= 184 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 7282
all 8156
all 8157
* 7908 5
s 8159
= 254 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 142
= 17 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
imp 8173 89
imp 8158 8174
imp 8175 89
imp 8176 89
imp 386 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
s 8151
= 184 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 7282
all 8191
all 8192
s 7908
* 8194 5
s 8195
= 444 8196
imp 8197 89
all 8198
imp 8199 89
* 1 8196
+ 8201 127
= 17 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8200 8207
imp 8208 89
imp 8209 89
imp 8193 8210
imp 8211 89
imp 8212 89
imp 386 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
= 59 2011
imp 8222 89
all 8223
imp 8224 89
imp 8225 400
imp 1676 8226
all 8227
imp 8228 1151
imp 8228 89
imp 8230 1153
imp 8231 89
imp 8229 8232
imp 8233 89
imp 8221 8234
imp 8185 8235
all 8236
spec 7415 2275 7416
spec 8237 5 8238
spec 8150 127 8239
mp 8086 8240 2506
mp 8059 8241 2506
mp 8029 2506 2506
intro 8243
intro 8244
mp 8031 8242 8245
intro 8246
dne 8247
= 6850 1689
imp 8249 89
all 8250
imp 8251 89
= 500 51
= 51 500
= 1653 391
imp 8255 89
all 8256
imp 8257 89
= 51 1
imp 8259 89
imp 5046 8260
spec 204 51 2506
spec 8261 500 8262
= 1 391
imp 1658 8264
imp 510 8265
all 8266
imp 8267 89
imp 8258 8268
mp 8258 2506 2506
intro 8270
intro 8271
mp 8269 2506 8272
intro 8273
dne 8274
mp 8258 8263 8275
refl 500
law 8277
subst 8264 500 51 2506 8278
mp 8254 8276 8279
intro 8280
= 6850 391
imp 8282 89
all 8283
imp 8284 89
imp 510 8023
= 6850 2345
imp 8287 89
all 8288
imp 8289 89
= 7442 2267
imp 8291 89
all 8292
imp 8293 89
imp 7437 7448
imp 8294 8295
* 555 1
= 8297 17
imp 8298 89
all 8299
imp 8300 89
imp 1179 7579
imp 8301 8302
all 8303
spec 1185 500 2506
spec 8304 2278 8305
spec 8296 2275 8306
= 2278 2278
spec 8288 255 2506
mp 8308 8309 7464
intro 8310
mp 8290 8307 8311
mp 8025 8312 2506
spec 8286 500 8313
spec 92 500 2506
mp 8285 8314 8315
mp 8252 8316 2506
mp 8253 8281 8317
intro 8318
= 2275 2275
spec 8250 142 2506
refl 2275
law 8322
mp 8320 8321 8323
intro 8324
mp 8252 8319 8325
intro 8326
mp 8026 8248 8327
subst 2808 127 5 8328 5188
= 18 25
imp 7127 7173
imp 7128 1454
imp 8332 89
imp 8331 8333
imp 5155 7194
imp 8335 89
imp 8336 89
imp 386 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 7479 7228
imp 8346 89
imp 8347 89
imp 386 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 7505 1151
imp 7506 1153
imp 8358 89
imp 8357 8359
imp 8360 89
imp 7164 8361
imp 8356 8362
imp 7758 7301
imp 8364 89
imp 8365 89
imp 386 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 7317 4073
all 8375
all 8376
imp 8377 7337
imp 8378 89
imp 8379 89
imp 386 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 559 7349
all 8389
imp 8390 1151
imp 8390 89
imp 8392 1153
imp 8393 89
imp 8391 8394
imp 8395 89
imp 8388 8396
imp 8374 8397
all 8398
= 59 5701
imp 8400 89
all 8401
imp 8402 89
imp 8403 401
all 8404
imp 8405 421
imp 8405 89
imp 8407 435
imp 8408 89
imp 8406 8409
imp 8410 89
imp 322 8411
imp 554 8412
all 8413
all 8414
imp 8415 638
imp 8416 89
imp 8417 89
imp 386 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 1119 8412
all 8427
all 8428
imp 8429 1139
imp 8430 89
imp 8431 89
imp 386 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 1879 607
all 8441
imp 8442 1151
imp 8442 89
imp 8444 1153
imp 8445 89
imp 8443 8446
imp 8447 89
imp 8440 8448
imp 8426 8449
all 8450
all 8451
spec 1162 255 2506
spec 8452 142 8453
spec 8399 1 8454
spec 8363 17 8455
mp 7900 8456 2506
mp 8345 8457 2506
mp 8332 2506 2506
intro 8459
intro 8460
mp 8334 8458 8461
intro 8462
dne 8463
mp 7128 8464 2506
subst 1222 17 1 8465 5066
subst 8330 1 17 8466 5021
subst 8018 5 127 8329 8467
imp 395 8023
all 8469
imp 8470 89
imp 8090 3985
all 8472
all 8473
= 444 8095
imp 8475 89
all 8476
imp 8477 89
+ 8100 127
= 17 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8478 8484
imp 8485 89
imp 8486 89
imp 8474 8487
imp 8488 89
imp 8489 89
imp 386 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 510 8139
all 8499
imp 8500 89
imp 8501 8017
imp 8498 8502
spec 7539 2275 7540
spec 8503 8 8504
mp 7980 8505 2506
imp 659 7254
all 8507
imp 731 7254
all 8509
imp 4421 8510
spec 1190 142 2506
spec 8511 255 8512
imp 8022 7254
all 8514
= 1311 1689
imp 8516 89
all 8517
imp 8518 89
= 4765 2020
imp 8520 89
all 8521
imp 8522 89
imp 8138 1177
all 8524
imp 8525 4421
imp 8523 8526
imp 1179 7439
imp 6854 8528
all 8529
spec 1185 142 2506
spec 8530 2275 8531
spec 8527 255 8532
= 3266 2275
spec 8517 500 2506
= 1 1689
spec 7460 142 7461
subst 8536 2275 3266 8537 8323
mp 8534 8535 8538
intro 8539
mp 8519 8533 8540
imp 731 7349
all 8542
imp 7439 8543
spec 1190 255 2506
spec 8544 2275 8545
mp 8470 8546 2506
mp 8515 8541 8547
mp 8508 8513 8548
mp 7127 2506 8549
intro 8550
mp 8471 8506 8551
subst 8017 8 2134 8468 8552
mp 7946 2506 8553
intro 8554
s 18
= 8556 3202
= 8556 25
mp 8331 2506 2506
intro 8559
intro 8560
mp 8334 8458 8561
intro 8562
dne 8563
mp 7127 8564 2506
subst 1222 17 208 8565 5066
= 8556 1
+ 5 208
+ 17 6
= 1 8569
= 8569 1
= 8569 25
refl 8568
law 8573
subst 8572 208 371 3250 8574
subst 8571 4520 5338 5384 8575
subst 8570 8568 5338 8576 8574
= 8556 208
refl 9
law 8579
subst 8578 8 13 5376 8580
subst 8567 7548 7616 7649 8581
subst 8567 7616 5338 7632 8582
subst 8567 5338 8568 8577 8583
subst 8558 208 17 8566 8584
subst 8557 5 127 8329 8585
= 1080 7992
imp 8587 89
all 8588
imp 8589 89
+ 7997 276
= 17 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8590 8596
imp 8597 89
imp 8598 89
imp 7989 8599
imp 8600 89
imp 8601 89
imp 386 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8500 8610
imp 8498 8611
spec 7692 2275 7693
spec 8612 8 8613
mp 7980 8614 2506
imp 731 8139
all 8616
imp 8525 8617
spec 1190 2275 2506
spec 8618 255 8619
imp 8508 89
imp 7505 8621
imp 8622 89
imp 8515 8623
imp 8623 8515
imp 8625 89
imp 8624 8626
imp 4421 89
imp 7448 8628
imp 8629 89
imp 8525 8630
imp 8630 8525
imp 8632 89
imp 8631 8633
imp 8634 89
spec 7587 142 7588
spec 8635 255 8636
mp 8625 2506 2506
intro 8638
intro 8639
mp 8627 8637 8640
intro 8641
dne 8642
= 7442 391
imp 8644 89
all 8645
imp 8646 89
= 1 506
imp 1658 8648
imp 559 8649
= 1653 506
imp 8651 89
all 8652
imp 8653 89
all 8650
imp 8655 89
imp 8654 8656
mp 8655 2506 2506
intro 8658
intro 8659
mp 8657 2506 8660
intro 8661
dne 8662
spec 8650 1 8663
mp 510 8664 2506
mp 1658 8665 2506
subst 510 1 391 8666 2506
mp 8647 2506 8667
intro 8668
dne 8669
intro 8670
intro 8671
gen 8672
mp 7505 2506 8673
spec 8544 142 8545
mp 7127 8675 2506
mp 8508 8674 8676
intro 8677
mp 8623 8643 8678
mp 8515 8620 8679
mp 8470 8615 8680
subst 8017 9 2134 8586 8681
mp 7946 2506 8682
intro 8683
mp 7128 8555 8684
intro 8685
dne 8686
intro 8687
= 2187 8095
imp 8689 89
all 8690
imp 8691 89
+ 8100 2185
= 17 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8692 8698
imp 8699 89
imp 8700 89
imp 8474 8701
imp 8702 89
imp 8703 89
imp 386 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 7503 8712
imp 8120 8713
= 444 7287
imp 8715 89
all 8716
imp 8717 89
+ 7292 127
= 17 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
imp 8726 89
imp 7758 8727
imp 8728 89
imp 8729 89
imp 386 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8155 4073
all 8739
all 8740
= 1723 8160
imp 8742 89
all 8743
imp 8744 89
+ 8165 1721
= 17 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8745 8751
imp 8752 89
imp 8753 89
imp 8741 8754
imp 8755 89
imp 8756 89
imp 386 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8738 8765
imp 8185 8766
all 8767
spec 8768 5 2506
spec 8714 1 8769
mp 8086 8770 2506
mp 7900 8771 2506
mp 7980 8688 8772
mp 7946 2506 8773
intro 8774
gen 8775
mp 7902 7907 8776
intro 8777
dne 8778
mp 7889 2506 8779
intro 8780
gen 8781
mp 7834 7853 8782
intro 8783
dne 8784
intro 8785
intro 8786
gen 8787
gen 8788
intro 8789
intro 8790
intro 8791
gen 8792
gen 8793
gen 8794
mp 1824 7808 8795
intro 8796
= 701 757
imp 8798 89
all 8799
imp 8800 89
= 1344 1438
imp 8802 89
all 8803
imp 8804 89
= 59 7069
imp 8806 89
all 8807
imp 8808 89
imp 8809 1177
all 8810
imp 602 1177
all 8812
imp 8811 8813
imp 8805 8814
imp 659 1177
all 8816
imp 1179 8817
imp 6189 8818
all 8819
spec 1185 17 2506
spec 8820 69 8821
spec 8815 1 8822
= 69 69
spec 8799 5 2506
refl 69
law 8826
mp 8824 8825 8827
intro 8828
mp 8801 8823 8829
mp 1640 8830 2506
mp 1181 2506 8831
= 70 757
imp 8833 89
all 8834
imp 8835 89
= 701 1438
imp 8837 89
all 8838
imp 8839 89
imp 8811 1181
imp 8840 8841
imp 4736 89
imp 1179 8813
imp 8843 8844
all 8845
spec 1185 5 2506
spec 8846 69 8847
spec 8842 1 8848
= 3298 69
spec 8834 17 2506
= 1 757
spec 6002 5 6003
subst 8852 69 3298 8853 8827
mp 8850 8851 8854
intro 8855
mp 8836 8849 8856
mp 1640 8857 2506
mp 1179 8832 8858
intro 8859
intro 8860
mp 1644 2506 8861
imp 1638 399
imp 399 1638
imp 8864 89
imp 8863 8865
imp 731 3962
all 8867
imp 731 4049
all 8869
imp 8809 606
imp 606 8809
imp 8872 89
imp 8871 8873
imp 8874 89
imp 8870 8875
* 500 17
= 59 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 731
imp 731 8881
imp 8883 89
imp 8882 8884
imp 8885 89
imp 8510 8886
all 8887
spec 1633 127 2506
spec 8888 17 8889
spec 8876 1 8890
imp 399 3962
all 8892
= 70 127
imp 8894 89
all 8895
imp 8896 89
imp 1181 1179
imp 8897 8898
spec 1185 1 2506
spec 1184 5 8900
spec 8899 127 8901
mp 731 8902 2506
imp 8817 8870
spec 1190 127 2506
spec 8904 5 8905
mp 1826 8906 2506
mp 8893 8903 8907
mp 8868 8891 8908
mp 8863 2506 2506
intro 8910
intro 8911
mp 8866 8909 8912
intro 8913
dne 8914
mp 1638 8915 2506
mp 399 4710 8916
mp 731 8917 2506
intro 8918
intro 8919
gen 8920
intro 8921
mp 1179 2506 2506
intro 8923
intro 8924
mp 1642 2506 8925
intro 8926
dne 8927
mp 1179 8922 8928
intro 8929
mp 1181 2506 2506
intro 8931
intro 8932
mp 1642 2506 8933
intro 8934
dne 8935
mp 1181 8930 8936
intro 8937
mp 1643 8938 2506
intro 8939
mp 1645 8862 8940
intro 8941
gen 8942
gen 8943
gen 8944
mp 1651 8797 8945
intro 8946
imp 1579 731
imp 731 1579
imp 8949 89
imp 8948 8950
= 59 2231
imp 8952 89
all 8953
imp 8954 89
imp 8955 399
imp 399 8955
imp 8957 89
imp 8956 8958
imp 8959 89
imp 8868 8960
= 59 161
imp 8962 89
all 8963
imp 8964 89
imp 8965 606
imp 606 8965
imp 8967 89
imp 8966 8968
imp 8969 89
imp 1188 8970
all 8971
spec 1622 5 2506
spec 8972 17 8973
spec 8961 1 8974
mp 1625 8975 2506
mp 8948 2506 2506
intro 8977
intro 8978
mp 8951 8976 8979
intro 8980
dne 8981
subst 1167 69 3298 8853 2506
mp 1579 8982 8983
intro 8984
mp 1626 2506 8985
= 70 163
imp 8987 89
all 8988
imp 8989 89
imp 8897 8990
spec 712 1 2506
spec 711 5 8992
spec 8991 17 8993
mp 731 8994 2506
subst 1167 3298 69 8854 8995
intro 8996
mp 1627 8986 8997
intro 8998
intro 8999
gen 9000
gen 9001
gen 9002
mp 1634 8947 9003
intro 9004
* 17 51
spec 53 17 2506
= 59 163
imp 9008 89
all 9009
imp 9010 89
imp 399 1598
imp 731 9012
all 9013
imp 9014 89
imp 1594 9015
imp 9016 89
imp 9017 89
imp 97 9018
imp 9019 89
= 55 127
imp 9021 89
all 9022
imp 9023 89
imp 606 1598
imp 399 9025
all 9026
imp 9027 89
imp 9024 9028
imp 9029 89
imp 9030 89
imp 1594 9031
imp 9032 89
* 142 51
= 59 9034
imp 9035 89
all 9036
imp 9037 89
imp 1638 9038
imp 8965 9039
imp 9033 9040
= 55 142
imp 9042 89
all 9043
imp 9044 89
imp 602 1598
imp 606 9046
all 9047
imp 9048 89
imp 9045 9049
imp 9050 89
imp 9051 89
imp 9024 9052
imp 9053 89
= 59 9006
imp 9055 89
all 9056
imp 9057 89
imp 1574 9058
imp 1579 9059
imp 9054 9060
all 9061
imp 659 606
imp 602 9063
all 9064
imp 9065 89
imp 1551 9066
imp 9067 89
imp 9068 89
imp 1555 9069
imp 9070 89
imp 1569 1579
imp 1574 9072
imp 9071 9073
all 9074
all 9075
spec 1586 1 2506
spec 1585 5 9077
spec 9076 51 9078
spec 9062 17 9079
spec 9041 1 9080
spec 1609 1 2506
spec 1608 5 9082
mp 1188 9083 2506
mp 9020 9081 9084
= 3188 70
spec 9009 17 2506
subst 7018 70 3188 6004 7015
mp 9086 9087 9088
intro 9089
mp 9011 9085 9090
mp 1614 9091 2506
subst 1167 9006 17 9007 9092
intro 9093
mp 1615 2506 9094
= 70 1342
imp 9096 89
all 9097
imp 9098 89
imp 4692 9099
spec 711 17 8992
spec 9100 5 9101
mp 399 9102 2506
intro 9103
mp 1616 9095 9104
intro 9105
intro 9106
gen 9107
gen 9108
gen 9109
mp 1623 9005 9110
intro 9111
spec 97 5 2506
mp 1594 2506 9113
spec 97 1 2506
mp 97 2506 9115
spec 1589 1 2506
spec 1588 51 9117
mp 731 4711 2506
mp 400 9118 9119
intro 9120
intro 9121
gen 9122
mp 1601 9116 9123
intro 9124
mp 1604 9114 9125
intro 9126
intro 9127
gen 9128
gen 9129
mp 1610 9112 9130
intro 9131
spec 92 5 2506
subst 1171 5 1 2506 9133
intro 9134
gen 9135
gen 9136
mp 1590 9132 9137
intro 9138
imp 1241 89
= 59 2936
imp 9141 89
all 9142
imp 9143 89
= 59 2234
imp 9145 89
all 9146
imp 9147 89
* 142 391
= 59 9149
imp 9150 89
all 9151
imp 9152 89
= 59 3266
imp 9154 89
all 9155
imp 9156 89
imp 9157 731
imp 9153 9158
all 9159
imp 9160 89
imp 9148 9161
imp 9162 89
imp 9163 89
imp 9144 9164
imp 9165 89
imp 9166 89
all 9167
= 59 2927
imp 9169 89
all 9170
imp 9171 89
imp 9172 1261
all 9173
imp 9174 89
imp 731 9175
imp 9176 89
imp 9177 89
imp 9153 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
* 5 142
spec 1531 9184 2506
spec 9183 3191 9185
= 70 2231
imp 9187 89
all 9188
imp 9189 89
= 701 2234
imp 9191 89
all 9192
imp 9193 89
= 701 2936
imp 9195 89
all 9196
imp 9197 89
mp 9163 2506 2506
intro 9199
intro 9200
mp 9165 2506 9201
intro 9202
dne 9203
mp 9160 2506 2506
intro 9205
intro 9206
mp 9162 9204 9207
intro 9208
dne 9209
spec 9159 17 9210
= 1565 1565
spec 9196 255 2506
refl 1565
law 9214
mp 9212 9213 9215
intro 9216
mp 9198 9211 9217
= 1570 1570
spec 9192 142 2506
refl 1570
law 9221
mp 9219 9220 9222
intro 9223
mp 9194 9218 9224
* 142 255
= 701 9226
imp 9227 89
all 9228
imp 9229 89
= 70 9226
imp 9231 89
all 9232
imp 9233 89
= 1344 5
imp 9235 89
all 9236
imp 9237 89
imp 1171 9238
imp 1369 9239
imp 1167 2829
imp 6189 9241
all 9242
spec 1175 17 2506
spec 9243 5 9244
spec 9240 2231 9245
= 701 3266
imp 9247 89
all 9248
imp 9249 89
= 701 9149
imp 9251 89
all 9252
imp 9253 89
= 59 2223
imp 9255 89
all 9256
imp 9257 89
imp 9258 399
imp 9172 9259
= 70 3266
imp 9261 89
all 9262
imp 9263 89
all 9260
imp 9265 89
imp 9264 9266
= 70 9149
imp 9268 89
all 9269
imp 9270 89
imp 9267 89
imp 9272 89
imp 9271 9273
mp 9272 2506 2506
intro 9275
intro 9276
mp 9274 2506 9277
intro 9278
dne 9279
mp 9265 2506 2506
intro 9281
intro 9282
mp 9267 9280 9283
intro 9284
dne 9285
spec 9260 17 9286
mp 9254 9287 2506
mp 9250 9288 2506
mp 705 9246 9289
= 59 7455
imp 9291 89
all 9292
imp 9293 89
* 4747 1
= 9295 1309
imp 9296 89
all 9297
imp 9298 89
imp 1167 9299
* 8877 1
= 9301 4764
imp 9302 89
all 9303
imp 9304 89
imp 1167 9305
all 9306
spec 1540 127 2506
spec 9307 1 9308
spec 9300 142 9309
imp 395 659
imp 510 9311
= 1311 500
imp 9313 89
all 9314
imp 9315 89
all 9312
imp 9317 89
imp 9316 9318
= 1311 391
imp 9320 89
all 9321
imp 9322 89
imp 9319 89
imp 9324 89
imp 9323 9325
mp 9324 2506 2506
intro 9327
intro 9328
mp 9326 2506 9329
intro 9330
dne 9331
mp 9317 2506 2506
intro 9333
intro 9334
mp 9319 9332 9335
intro 9336
dne 9337
spec 9312 1 9338
* 1342 1
= 9340 9149
imp 9341 89
all 9342
imp 9343 89
imp 1491 89
= 142 0
imp 9346 89
imp 9299 1167
imp 9347 9348
= 255 0
imp 9350 89
imp 9305 1167
imp 9351 9352
all 9353
spec 1546 127 2506
spec 9354 1 9355
spec 9349 500 9356
mp 9345 9357 2506
= 1 1342
refl 701
law 9360
subst 9359 701 5 2506 9361
mp 9271 2506 2506
intro 9363
intro 9364
mp 9274 2506 9365
intro 9366
dne 9367
subst 9172 5 701 9362 9368
mp 9344 9358 9369
mp 395 9339 9370
= 9340 3266
imp 9372 89
all 9373
imp 9374 89
spec 9349 255 9356
mp 9345 9376 2506
mp 9264 2506 2506
intro 9378
intro 9379
mp 9267 9280 9380
intro 9381
dne 9382
subst 9258 5 701 9362 9383
mp 9375 9377 9384
mp 659 9371 9385
mp 602 9310 9386
subst 9294 701 5 2506 9387
mp 9234 9290 9388
mp 9230 2506 9389
intro 9390
gen 9391
mp 1170 9225 9392
intro 9393
dne 9394
mp 9190 2506 9395
intro 9396
gen 9397
mp 9168 9186 9398
intro 9399
dne 9400
mp 1579 2506 9401
intro 9402
= 1 1575
= 3225 0
subst 1242 5 0 2506 4128
spec 49 17 2506
subst 9405 0 5 9406 9407
refl 3298
law 9409
subst 9404 3298 0 9408 9410
spec 102 1 2506
subst 1167 0 3298 9411 9412
mp 1579 2506 9413
intro 9414
mp 9140 9403 9415
intro 9416
dne 9417
intro 9418
intro 9419
intro 9420
gen 9421
gen 9422
gen 9423
gen 9424
gen 9425
mp 1587 9139 9426
intro 9427
spec 703 1 2506
= 142 208
imp 9430 89
all 9431
spec 213 127 2506
mp 9345 9433 2506
= 163 17
* 163 208
= 9436 235
* 161 208
* 127 208
= 9438 9439
= 161 127
imp 9440 9441
* 6499 208
= 9443 236
= 6499 5
imp 9444 9445
all 9446
spec 244 163 2506
spec 9447 17 9448
spec 9442 1 9449
* 161 1
= 9451 701
* 161 255
= 9453 1
* 1438 5
* 7069 17
= 9456 1
* 1 255
= 1311 9458
spec 66 142 2506
spec 9459 17 9460
subst 9457 161 1570 9461 2506
* 5 2231
= 1 9456
* 2231 5
* 9226 17
= 9466 1
* 127 9184
* 142 1565
= 9469 1
* 3191 142
* 1570 1
* 17 1344
= 9472 9473
* 163 1
* 127 59
= 9475 9476
all 9477
spec 86 5 2506
spec 9478 127 9479
spec 9474 142 9480
* 163 142
= 9453 9458
refl 9482
law 9484
subst 9483 163 3191 6416 9485
= 1 9453
* 142 70
= 9451 9488
* 1309 1
* 255 59
= 9490 9491
all 9492
spec 86 127 2506
spec 9493 5 9494
spec 9489 142 9495
subst 9487 9482 9468 9496 9485
subst 9470 9482 9471 9486 9497
subst 9470 9471 9463 9481 9498
* 127 1342
* 142 4747
= 9501 1344
spec 9459 5 9460
refl 9500
law 9504
subst 9502 1342 9184 9503 9505
* 9226 1
* 142 1311
= 9507 9508
spec 9493 142 9494
spec 9509 5 9510
subst 9467 9500 9468 9506 9511
subst 9467 9468 9463 9499 9512
= 9456 3188
spec 9459 127 9460
refl 9455
law 9516
subst 9514 1438 2231 9515 9517
subst 9457 9465 9463 9513 9518
subst 9464 9455 9463 9519 9517
subst 9454 9471 9463 9481 9486
subst 9454 9463 9455 9520 9521
subst 9454 9455 1570 9462 9522
subst 9452 142 208 2506 9523
mp 9437 9450 9524
mp 9435 2506 9525
intro 9526
gen 9527
mp 9432 9434 9528
intro 9529
dne 9530
mp 1164 9429 9531
intro 9532
mp 705 2506 9533
intro 9534
gen 9535
mp 1536 2506 9536
intro 9537
dne 9538
intro 9539
intro 9540
gen 9541
gen 9542
gen 9543
mp 1547 9428 9544
intro 9545
* 1438 1
= 9547 161
imp 9548 89
all 9549
imp 9550 89
spec 9549 1 2506
= 9455 1
* 127 70
* 142 163
= 9555 1344
refl 9554
law 9557
subst 9556 70 5 2506 9558
* 1 1575
= 1 9555
= 9555 1
* 127 3188
* 142 3191
= 9564 1
* 1 757
* 5 1438
= 9567 59
spec 6414 17 6415
refl 9566
law 9570
subst 9568 757 1575 9569 9571
* 3225 17
* 9184 1
* 5 1344
= 9574 9575
spec 86 1 2506
spec 85 127 9577
spec 9576 17 9578
* 701 17
* 1342 127
= 9581 3225
spec 6414 1 6415
refl 9580
law 9584
subst 9582 701 3225 9583 9585
= 1 9581
* 142 59
= 9340 9588
spec 9493 1 9494
spec 9589 17 9590
subst 9587 9580 9563 9591 9585
subst 9565 9580 9573 9586 9592
subst 9565 9573 9566 9579 9593
subst 9565 9566 9560 9572 9594
subst 9556 70 3188 6004 9558
subst 9562 9563 9560 9595 9596
subst 9561 9554 9560 9597 9558
* 1575 1
= 9465 1
* 17 3225
= 9468 1
* 3188 127
* 3191 1
* 5 701
= 9604 9605
spec 85 17 9577
spec 9606 127 9607
* 70 127
= 9482 6413
refl 9609
law 9611
subst 9610 70 3188 6004 9612
= 1 9482
all 9589
spec 86 17 2506
spec 9615 1 9616
spec 9477 127 9617
subst 9614 9609 9601 9618 9612
subst 9602 9609 9603 9613 9619
subst 9602 9603 9560 9608 9620
* 17 701
= 9500 701
refl 9622
law 9624
subst 9623 701 3225 9583 9625
* 2231 1
* 127 1344
= 9627 9628
spec 9615 127 9616
spec 9629 1 9630
subst 9600 9622 9601 9626 9631
subst 9600 9601 9560 9621 9632
= 9455 64
refl 1533
law 9635
subst 9634 757 1575 9569 9636
subst 9553 9599 9560 9633 9637
subst 9553 9560 9554 9598 9638
subst 9553 9554 163 9559 9639
mp 1534 9552 9640
intro 9641
mp 9551 2506 9642
intro 9643
gen 9644
mp 1166 2506 9645
intro 9646
dne 9647
intro 9648
gen 9649
gen 9650
gen 9651
mp 1541 9546 9652
intro 9653
= 25 17
imp 9655 89
all 9656
imp 9657 89
= 128 127
imp 9659 89
all 9660
imp 9661 89
imp 602 1261
all 9663
imp 9664 89
imp 731 9665
imp 9666 89
imp 9667 89
imp 606 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9662 9673
= 25 142
imp 9675 89
all 9676
imp 9677 89
imp 9678 1526
all 9679
spec 1529 5 2506
spec 9680 5 9681
spec 9674 1 9682
spec 107 5 2506
mp 9658 9683 9684
gen 9685
gen 9686
mp 1532 9654 9687
intro 9688
= 25 276
imp 9690 89
all 9691
imp 9692 89
imp 9693 1526
all 9694
all 9695
imp 1529 9696
all 9697
= 25 0
imp 9699 89
all 9700
imp 9701 89
imp 9702 1526
all 9703
all 9704
ind 1529
imp 399 1197
all 9707
imp 9708 89
imp 92 9709
imp 9710 89
imp 9711 89
imp 731 9712
imp 9713 89
spec 1524 1 2506
= 70 17
imp 9716 89
all 9717
imp 9718 89
imp 399 399
imp 731 9720
all 9721
imp 9722 89
imp 9719 9723
imp 9724 89
imp 9725 89
imp 1167 9726
imp 9727 89
spec 1195 5 2506
mp 9702 9729 2506
subst 1242 5 0 9730 4128
spec 1205 1 2506
subst 9728 0 5 9731 9732
mp 9714 9715 9733
intro 9734
intro 9735
gen 9736
gen 9737
mp 9705 9706 9738
imp 1221 1153
= 1224 17
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 819 9745
imp 9746 89
imp 874 9747
imp 9748 89
imp 9740 9749
imp 9750 89
imp 9751 89
all 9752
spec 1259 1 2506
spec 1258 5 9754
imp 1517 89
all 9756
imp 9757 89
imp 1395 89
all 9759
= 25 255
imp 9761 89
all 9762
imp 9763 89
imp 9764 1526
= 25 500
imp 9766 89
all 9767
imp 9768 89
imp 9769 1526
all 9770
spec 9771 1 2506
spec 9765 17 9772
= 7 253
imp 9774 89
all 9775
imp 9776 89
spec 715 1 2506
spec 714 127 9778
= 128 253
imp 9780 89
all 9781
imp 9782 89
imp 936 201
imp 1497 9784
spec 6925 17 6926
spec 9785 276 9786
mp 9748 2506 2506
intro 9788
intro 9789
mp 9750 2506 9790
intro 9791
dne 9792
imp 5034 89
= 2 127
imp 9795 89
all 9796
imp 9797 89
spec 6991 17 6992
spec 112 17 2506
mp 9798 9799 9800
subst 206 0 17 2506 6997
mp 1221 2506 9802
intro 9803
mp 9794 9801 9804
mp 874 9793 9805
mp 819 2506 2506
intro 9807
intro 9808
mp 9746 9806 9809
intro 9810
dne 9811
mp 819 9787 9812
mp 9783 9813 2506
mp 9777 9779 9814
mp 772 9773 9815
imp 659 1379
all 9817
imp 9818 89
imp 606 9819
imp 9820 89
imp 9821 89
imp 602 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
spec 9825 1 2506
= 17 127
imp 9346 9829
= 371 255
imp 9831 89
all 9832
imp 9833 89
+ 1311 127
= 9835 142
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 1437 9840
imp 9841 89
imp 9834 9842
imp 9843 89
imp 9830 9844
imp 9845 89
imp 659 731
imp 606 9847
all 9848
imp 9849 89
imp 602 9850
imp 9851 89
imp 9852 89
imp 399 9853
imp 9854 89
imp 9855 9824
imp 9846 9856
= 5 142
imp 9350 9858
= 371 500
imp 9860 89
all 9861
imp 9862 89
+ 4765 17
= 9864 255
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 983 9869
imp 9870 89
imp 9863 9871
imp 9872 89
imp 9859 9873
imp 9874 89
imp 395 731
imp 399 9876
all 9877
imp 9878 89
imp 659 9879
imp 9880 89
imp 9881 89
imp 731 9882
imp 9883 89
imp 395 9847
all 9885
imp 9886 89
imp 602 9887
imp 9888 89
imp 9889 89
imp 659 9890
imp 9891 89
imp 9884 9892
imp 9875 9893
all 9894
= 500 0
imp 9896 1492
= 371 391
imp 9898 89
all 9899
imp 9900 89
+ 6850 17
= 9902 127
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 554 9907
imp 9908 89
imp 9901 9909
imp 9910 89
imp 9897 9911
imp 9912 89
imp 510 731
imp 399 9914
all 9915
imp 9916 89
imp 395 9917
imp 9918 89
imp 9919 89
imp 731 9920
imp 9921 89
imp 510 1270
all 9923
imp 9924 89
imp 399 9925
imp 9926 89
imp 9927 89
imp 395 9928
imp 9929 89
imp 9922 9930
imp 9913 9931
all 9932
all 9933
spec 1522 127 2506
spec 9934 17 9935
spec 9895 5 9936
spec 9857 1 9937
mp 1509 9938 2506
mp 1395 9939 2506
mp 1517 9828 9940
intro 9941
mp 9827 2506 9942
intro 9943
gen 9944
mp 9760 9816 9945
intro 9946
dne 9947
mp 9758 2506 9948
intro 9949
gen 9950
mp 9753 9755 9951
intro 9952
dne 9953
mp 1526 2506 9954
intro 9955
subst 9728 0 5 9406 9732
mp 9714 9715 9957
intro 9958
mp 1526 2506 9959
intro 9960
mp 9140 9956 9961
intro 9962
dne 9963
intro 9964
gen 9965
gen 9966
intro 9967
gen 9968
mp 9698 9739 9969
mp 1530 9689 9970
intro 9971
imp 602 9847
all 9973
imp 9974 89
imp 602 9975
imp 9976 89
imp 9977 89
imp 606 9978
imp 9979 89
imp 9980 9824
imp 659 1261
all 9982
imp 9983 89
imp 731 9984
imp 9985 89
imp 9986 89
imp 602 9987
imp 9988 89
imp 399 9847
all 9990
imp 9991 89
imp 602 9992
imp 9993 89
imp 9994 89
imp 731 9995
imp 9996 89
imp 9989 9997
all 9998
spec 1281 17 2506
spec 9999 127 10000
spec 9981 1 10001
+ 142 1311
= 1320 10003
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
+ 142 4764
+ 255 4765
= 10011 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 9855 9980
imp 10019 10020
* 391 5
+ 255 10022
+ 127 6850
= 10023 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 602 9876
all 10032
imp 10033 89
imp 659 10034
imp 10035 89
imp 10036 89
imp 606 10037
imp 10038 89
imp 10039 9884
imp 10031 10040
all 10041
* 506 5
+ 142 10043
+ 127 7442
= 10044 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 606 9914
all 10053
imp 10054 89
imp 395 10055
imp 10056 89
imp 10057 89
imp 399 10058
imp 10059 89
imp 10060 9922
imp 10052 10061
all 10062
all 10063
spec 1400 127 2506
spec 10064 5 10065
spec 10042 17 10066
spec 10021 1 10067
imp 9346 1222
+ 1311 5
= 10070 142
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 1447 10075
imp 10076 89
imp 9834 10077
imp 10078 89
imp 10069 10079
imp 10080 89
+ 17 4764
= 10082 10012
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10081 10089
imp 1241 2808
= 1244 255
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
imp 249 10096
imp 10097 89
imp 688 10098
imp 10099 89
imp 10091 10100
imp 10101 89
+ 500 701
= 1297 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10102 10110
all 10111
spec 1489 17 2506
spec 10112 127 10113
spec 10090 5 10114
mp 1509 10115 2506
mp 10010 10068 10116
mp 1395 10117 2506
mp 1387 10002 10118
intro 10119
intro 10120
gen 10121
gen 10122
gen 10123
gen 10124
mp 1523 9972 10125
intro 10126
imp 1221 206
= 6950 142
imp 10129 89
imp 1406 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 874 10135
imp 10136 89
imp 10128 10137
imp 10138 89
imp 10139 89
all 10140
= 1207 255
imp 10142 89
imp 819 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 688 10148
imp 10149 89
imp 1424 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
spec 1432 17 2506
spec 10155 5 10156
+ 255 1344
= 1343 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
spec 10163 1 2506
+ 5 70
+ 127 4976
= 10167 10168
spec 1481 0 2506
= 1297 1
+ 163 17
= 10172 1
* 127 0
+ 142 10174
= 1 10175
= 10175 1
add0 127
law 10178
= 10175 143
refl 10168
law 10181
subst 10180 4976 0 7012 10182
subst 10177 3760 127 10179 10183
subst 10176 10168 127 10184 10182
= 5 127
imp 1221 10186
+ 701 17
= 10188 142
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 1038 10193
imp 10194 89
imp 874 10195
imp 10196 89
imp 10187 10197
imp 10198 89
imp 1491 1241
= 162 255
imp 10201 89
imp 1447 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 768 10207
imp 10208 89
imp 10200 10209
imp 10210 89
imp 1491 2808
+ 1344 5
= 10213 255
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 1406 10218
imp 10219 89
imp 768 10220
imp 10221 89
imp 10212 10222
imp 10223 89
imp 10224 10129
imp 10211 10225
imp 9346 1241
+ 4747 1
= 10228 500
imp 10229 89
imp 5571 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 9834 10235
imp 10236 89
imp 10227 10237
imp 10238 89
imp 9346 2819
= 10070 500
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 1447 10245
imp 10246 89
imp 9834 10247
imp 10248 89
imp 10240 10249
imp 10250 89
imp 10251 1449
imp 10239 10252
all 10253
= 1407 391
imp 10255 89
imp 1406 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 874 10261
imp 10262 89
imp 1402 10263
imp 10264 89
imp 1221 5679
= 1224 391
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 819 10271
imp 10272 89
imp 874 10273
imp 10274 89
imp 10266 10275
imp 10276 89
= 1207 500
imp 10277 10278
imp 10265 10279
all 10280
all 10281
spec 1477 127 2506
spec 10282 17 10283
spec 10254 1 10284
spec 10226 5 10285
mp 10139 10286 2506
mp 10199 10287 2506
subst 10173 127 10168 10185 10288
+ 3188 5
= 1 10172
= 10172 42
refl 1244
law 10293
subst 10292 70 3188 6004 10294
subst 10291 1244 10290 10295 10294
+ 5 3188
spec 3308 3188 3309
= 1297 25
refl 10167
law 10300
subst 10299 70 3188 6004 10301
subst 10171 10297 10290 10298 10302
subst 10171 10290 1244 10296 10303
subst 10171 1244 10168 10289 10304
mp 10169 10170 10305
intro 10306
mp 1483 10166 10307
intro 10308
mp 10165 2506 10309
intro 10310
gen 10311
mp 10141 10157 10312
intro 10313
dne 10314
intro 10315
gen 10316
gen 10317
gen 10318
mp 1490 10127 10319
intro 10320
imp 1491 1221
+ 1438 1
= 10323 255
imp 10324 89
imp 1447 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 768 10330
imp 10331 89
imp 10322 10332
imp 10333 89
imp 10224 1411
imp 10334 10335
imp 768 10336
imp 10251 1452
imp 10239 10338
imp 9834 10339
all 10340
imp 10278 89
imp 819 10342
imp 10343 89
imp 10277 10344
imp 10265 10345
imp 874 10346
all 10347
all 10348
spec 1471 127 2506
spec 10349 17 10350
spec 10341 5 10351
spec 10337 1 10352
mp 874 10353 9805
mp 1418 10354 2506
mp 1235 10355 2506
mp 1208 2506 2506
intro 10357
intro 10358
mp 1210 10356 10359
intro 10360
dne 10361
mp 1208 2506 10362
intro 10363
= 839 1
mp 1223 2506 2506
intro 10366
intro 10367
mp 1234 2506 10368
intro 10369
dne 10370
mp 1221 10371 2506
= 839 13
= 757 1
= 757 3188
subst 10375 17 0 2506 8827
subst 10374 3128 0 3131 10376
refl 1207
law 10378
subst 10373 69 0 10377 10379
subst 10365 2 1 5018 10380
subst 10365 1 127 10372 10381
mp 1208 2506 10382
intro 10383
mp 1542 10364 10384
intro 10385
dne 10386
intro 10387
intro 10388
gen 10389
gen 10390
gen 10391
gen 10392
mp 1478 10321 10393
intro 10394
mp 1415 2506 2506
intro 10396
intro 10397
mp 1417 2506 10398
intro 10399
dne 10400
mp 874 10401 2506
= 839 142
imp 10403 89
imp 1497 10404
imp 10405 89
= 1498 255
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 1497 10411
imp 10412 89
imp 1437 10408
imp 10414 89
+ 7069 1
= 10416 500
imp 10417 89
imp 5571 10418
imp 10419 89
= 127 1
imp 1492 89
imp 10421 10422
+ 1438 5
= 10424 255
imp 10425 89
imp 888 10426
imp 10427 89
= 444 500
imp 10429 89
all 10430
imp 10431 89
+ 7069 17
= 10433 500
imp 10434 89
imp 10432 10435
imp 10436 89
+ 1309 1
= 10438 500
imp 10439 89
imp 5571 10440
imp 10441 89
= 142 5
imp 10443 1455
imp 10444 89
imp 10442 10445
imp 10437 10446
= 254 391
imp 10448 89
all 10449
imp 10450 89
+ 2278 127
= 10452 391
imp 10453 89
imp 10451 10454
imp 10455 89
+ 4764 1
= 10457 391
imp 10458 89
imp 5694 10459
imp 10460 89
= 255 5
imp 10421 89
imp 10462 10463
imp 10464 89
imp 10461 10465
imp 10456 10466
all 10467
= 444 506
imp 10469 89
all 10470
imp 10471 89
+ 2345 17
= 10473 506
imp 10474 89
imp 10472 10475
imp 10476 89
= 7 506
imp 10478 89
all 10479
imp 10480 89
+ 10022 1
= 10482 506
imp 10483 89
imp 10481 10484
imp 10485 89
= 500 5
imp 10487 1455
imp 10488 89
imp 10486 10489
imp 10477 10490
all 10491
all 10492
= 444 555
imp 10494 89
all 10495
imp 10496 89
* 506 127
+ 10498 17
= 10499 555
imp 10500 89
imp 10497 10501
imp 10502 89
= 7 555
imp 10504 89
all 10505
imp 10506 89
+ 10043 1
= 10508 555
imp 10509 89
imp 10507 10510
imp 10511 89
imp 10512 1457
imp 10503 10513
all 10514
all 10515
all 10516
= 1439 1671
imp 10518 89
imp 1437 10519
imp 10520 89
= 1448 1671
imp 10522 89
imp 1447 10523
imp 10524 89
imp 10525 1457
imp 10521 10526
all 10527
all 10528
all 10529
all 10530
spec 1464 255 2506
spec 10531 142 10532
spec 10517 127 10533
spec 10493 5 10534
spec 10468 1 10535
spec 10447 17 10536
mp 10428 10537 2506
mp 10415 10538 2506
mp 1492 2506 2506
intro 10540
intro 10541
mp 10423 10539 10542
intro 10543
dne 10544
subst 10420 5 17 10545 2506
intro 10546
mp 1437 2506 2506
mp 10407 10548 2506
intro 10549
mp 10415 10547 10550
mp 1443 2506 10551
intro 10552
gen 10553
mp 10409 2506 10554
intro 10555
dne 10556
intro 10557
mp 10410 2506 2506
intro 10559
intro 10560
mp 10412 2506 10561
intro 10562
dne 10563
mp 10410 10558 10564
intro 10565
mp 1497 2506 2506
intro 10567
intro 10568
mp 10412 2506 10569
intro 10570
dne 10571
mp 1497 10566 10572
intro 10573
imp 1491 9858
imp 768 10413
imp 10576 89
imp 10575 10577
mp 10576 2506 2506
intro 10579
intro 10580
mp 10578 2506 10581
intro 10582
dne 10583
mp 768 10584 2506
mp 10413 10574 10585
intro 10586
mp 1408 2506 2506
intro 10588
intro 10589
mp 1410 2506 10590
intro 10591
dne 10592
mp 1408 10587 10593
intro 10594
mp 1406 2506 2506
intro 10596
intro 10597
mp 1410 2506 10598
intro 10599
dne 10600
mp 1406 10595 10601
intro 10602
mp 1411 10603 2506
mp 10406 2506 10604
intro 10605
gen 10606
mp 1413 10402 10607
intro 10608
dne 10609
intro 10610
intro 10611
intro 10612
gen 10613
gen 10614
gen 10615
gen 10616
mp 1472 10395 10617
intro 10618
= 255 208
imp 10620 89
all 10621
spec 746 142 2506
= 371 276
imp 10624 89
all 10625
imp 10626 89
= 371 253
imp 10628 89
all 10629
imp 10630 89
= 254 5
imp 10632 89
all 10633
imp 10634 89
imp 10635 692
imp 10631 10636
spec 5051 183 5052
spec 10637 142 10638
imp 112 475
spec 190 0 2506
spec 10640 17 10641
mp 9798 10642 9800
mp 10627 10639 10643
intro 10548
intro 10645
mp 1442 2506 10646
intro 10647
dne 10648
mp 1437 10644 10649
mp 9834 10623 10650
= 142 17
imp 1453 89
imp 10652 10653
imp 10654 89
= 254 6
imp 10656 89
all 10657
imp 10658 89
* 208 142
+ 10660 127
= 10661 500
imp 10662 89
imp 10659 10663
imp 10664 89
+ 3190 5
= 10666 500
imp 10667 89
imp 188 10668
imp 10669 89
= 128 255
imp 10671 89
all 10672
imp 10673 89
= 4174 127
imp 10675 89
all 10676
imp 10677 89
= 8 500
imp 10679 89
all 10680
imp 10681 89
= 255 1
imp 10682 10683
imp 6798 10684
spec 229 142 2506
spec 10685 17 10686
= 444 183
imp 10688 89
all 10689
imp 10690 89
+ 3195 17
= 10692 391
+ 58 142
= 10694 391
imp 10695 772
imp 10693 10696
imp 10691 10697
= 254 276
imp 10699 89
all 10700
imp 10701 89
* 183 5
+ 10703 127
= 10704 506
* 183 1
+ 10706 255
= 10707 506
imp 10708 219
imp 10705 10709
imp 10702 10710
all 10711
= 7181 253
imp 10713 89
all 10714
imp 10715 89
+ 3101 142
= 10717 555
= 282 555
imp 10719 219
imp 10718 10720
imp 10716 10721
all 10722
all 10723
= 262 1671
= 265 1671
imp 10726 219
imp 10725 10727
imp 260 10728
all 10729
all 10730
all 10731
= 262 1831
= 265 1831
imp 10734 219
imp 10733 10735
imp 260 10736
all 10737
all 10738
all 10739
all 10740
spec 274 500 2506
spec 10741 1 10742
spec 10732 5 10743
spec 10724 127 10744
spec 10712 17 10745
spec 10698 142 10746
mp 188 10747 2506
mp 10667 10748 2506
mp 10662 10749 2506
mp 10678 10687 10750
= 7181 183
imp 10752 89
all 10753
imp 10754 89
* 6 255
+ 10756 142
= 10757 391
+ 58 17
= 10759 391
imp 10760 10682
imp 10758 10761
imp 10755 10762
= 8035 276
imp 10764 89
all 10765
imp 10766 89
+ 10703 255
= 10768 506
+ 10706 127
= 10770 506
imp 10771 219
imp 10769 10772
imp 10767 10773
all 10774
+ 1115 1
= 10776 253
imp 10777 89
all 10778
imp 10779 89
+ 3101 500
= 10781 555
imp 10782 10720
imp 10780 10783
all 10784
all 10785
spec 10732 127 10743
spec 10786 5 10787
spec 10775 142 10788
spec 10763 17 10789
mp 10659 10790 2506
mp 10662 10791 2506
mp 10667 10792 2506
mp 10674 10751 10793
mp 10652 2506 10794
+ 10660 5
= 10661 10796
= 4491 42
imp 10798 10652
= 4175 13
imp 10800 10462
all 10801
spec 46 127 2506
spec 10802 5 10803
spec 10799 10660 10804
= 10757 1
= 391 1
= 10692 10759
refl 142
law 10809
subst 2819 142 17 10794 10810
refl 10666
law 10812
subst 10808 17 142 10811 10813
= 1 10692
subst 10815 10666 500 2506 10813
subst 10807 10666 10796 10814 10816
subst 10806 500 10796 10817 2506
mp 10797 10805 10818
mp 1453 10795 10819
intro 10820
intro 10821
mp 10667 2506 2506
intro 10823
intro 10824
mp 10669 2506 10825
intro 10826
dne 10827
mp 10667 10822 10828
intro 10829
mp 188 2506 2506
intro 10831
intro 10832
mp 10669 2506 10833
intro 10834
dne 10835
mp 188 10830 10836
intro 10837
+ 3225 17
= 10839 391
imp 10840 89
imp 6922 10841
imp 10842 89
subst 10843 255 208 2506 2506
mp 10670 10838 10844
intro 10845
mp 10662 2506 2506
intro 10847
intro 10848
mp 10664 2506 10849
intro 10850
dne 10851
mp 10662 10846 10852
intro 10853
mp 10659 2506 2506
intro 10855
intro 10856
mp 10664 2506 10857
intro 10858
dne 10859
mp 10659 10854 10860
intro 10861
= 7181 5
imp 10863 89
all 10864
imp 10865 89
+ 9458 142
= 10867 391
imp 10868 89
imp 10866 10869
imp 10870 89
subst 10871 255 208 2506 2506
mp 10665 10862 10872
mp 10655 2506 10873
intro 10874
gen 10875
mp 10622 10651 10876
intro 10877
dne 10878
intro 10879
intro 10880
gen 10881
gen 10882
gen 10883
gen 10884
gen 10885
gen 10886
mp 1465 10619 10887
intro 10888
= 1207 142
imp 10890 89
imp 819 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 692 10899
spec 1219 5 2506
spec 10900 1 10901
mp 692 10902 7001
imp 10141 89
imp 1491 206
imp 1452 89
all 10906
imp 10907 89
imp 768 10908
imp 10909 89
imp 10905 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
spec 10913 5 2506
imp 1411 10334
imp 1452 10239
all 10918
imp 10344 10265
all 10920
all 10921
spec 1422 127 2506
spec 10922 17 10923
spec 10919 5 10924
spec 10917 1 10925
mp 1211 10926 2506
mp 1418 10916 10927
intro 10928
mp 10915 2506 10929
intro 10930
gen 10931
mp 1213 2506 10932
intro 10933
dne 10934
mp 10904 2506 10935
intro 10936
gen 10937
mp 1216 10903 10938
intro 10939
dne 10940
mp 1431 2506 10941
intro 10942
= 0 0
imp 206 10944
+ 4975 1
= 10946 17
imp 10947 89
imp 249 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 692 10953
imp 10954 89
imp 10945 10955
imp 10956 89
spec 1429 0 2506
intro 6997
mp 10945 2506 10959
spec 5036 1 5037
mp 692 10961 2506
refl 1
law 10963
subst 1153 1 0 2506 10964
mp 3684 10962 10965
intro 10966
dne 10967
intro 10968
mp 10954 10960 10969
intro 10970
mp 10957 10958 10971
intro 10972
mp 1431 2506 10973
intro 10974
mp 207 10943 10975
intro 10976
dne 10977
gen 10978
gen 10979
mp 1433 10889 10980
intro 10981
= 371 183
imp 10983 89
all 10984
imp 10985 89
imp 201 692
imp 10986 10987
spec 5051 208 5052
spec 10988 17 10989
spec 10640 1 10641
mp 112 10991 6994
mp 475 10990 10992
mp 1210 2506 9809
intro 10994
dne 10995
mp 819 10993 10996
mp 874 5038 10997
mp 5034 10998 5067
intro 10999
dne 11000
intro 11001
mp 1402 2506 11002
spec 1412 1 2506
mp 1211 11004 2506
intro 11005
intro 11006
mp 1415 11003 11007
intro 11008
intro 11009
gen 11010
gen 11011
gen 11012
gen 11013
mp 1423 10982 11014
intro 11015
+ 127 69
+ 0 70
= 11017 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
spec 1307 1 2506
spec 1306 5 11026
+ 142 69
= 11028 11018
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
+ 142 70
= 11017 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
+ 142 163
+ 255 701
= 11044 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
+ 255 163
+ 17 701
= 11053 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
= 11044 11054
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11061 11068
imp 11052 11069
+ 255 1342
= 11071 1354
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
= 11071 1345
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 1352 11085
imp 11078 11086
all 11087
spec 1340 1 2506
spec 1339 5 11089
spec 11088 17 11090
spec 11070 0 11091
+ 127 70
= 11028 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
= 1297 11045
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11061 11107
spec 1364 1 2506
spec 1363 17 11109
spec 11108 5 11110
= 70 255
imp 11112 89
all 11113
imp 11114 89
+ 255 4764
+ 17 4765
= 11116 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 11061
imp 11115 11125
= 701 500
imp 11127 89
all 11128
imp 11129 89
+ 127 10022
+ 17 6850
= 11131 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 1352
imp 11130 11140
all 11141
spec 1374 1 2506
spec 1373 127 11143
spec 11142 17 11144
spec 11126 5 11145
mp 1384 2506 2506
intro 11147
intro 11148
mp 1386 2506 11149
intro 11150
dne 11151
mp 606 2506 2506
intro 11153
intro 11154
mp 1383 11152 11155
intro 11156
dne 11157
mp 606 11146 11158
mp 1319 11159 2506
mp 11100 11111 11160
mp 11043 11092 11161
spec 1377 1 2506
spec 1376 17 11163
mp 399 2506 2506
intro 11165
intro 11166
mp 1386 2506 11167
intro 11168
dne 11169
mp 399 11164 11170
mp 11035 11162 11171
mp 11025 11027 11172
mp 731 2506 11173
mp 606 2506 11158
imp 659 399
imp 602 11176
all 11177
imp 11178 89
imp 11115 11179
imp 11180 89
imp 11181 89
imp 4692 11182
mp 11181 2506 2506
intro 11184
intro 11185
mp 11183 2506 11186
intro 11187
dne 11188
mp 11178 2506 2506
intro 11190
intro 11191
mp 11180 11189 11192
intro 11193
dne 11194
spec 11177 1 11195
+ 255 69
= 11197 11018
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
spec 1306 127 11026
= 11197 11036
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
+ 500 163
= 11213 11045
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
= 11213 11054
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11061 11227
imp 11220 11228
+ 391 1342
= 11230 1354
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
= 11230 1345
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 1352 11244
imp 11237 11245
all 11246
spec 1339 127 11089
spec 11247 17 11248
spec 11229 0 11249
+ 255 70
= 11028 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
spec 11108 127 11110
= 70 500
imp 11260 89
all 11261
imp 11262 89
= 10023 11132
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 11061
imp 11263 11271
= 701 391
imp 11273 89
all 11274
imp 11275 89
+ 127 10043
+ 17 7442
= 11277 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 1352
imp 11276 11286
all 11287
spec 1373 142 11143
spec 11288 17 11289
spec 11272 127 11290
mp 602 11291 2506
+ 142 4765
= 11116 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
+ 500 10022
= 11301 11132
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
+ 17 10022
+ 500 6850
= 11309 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11308 11317
+ 17 10043
= 11319 10045
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11285 11326
all 11327
spec 1364 142 2506
spec 11328 127 11329
spec 11318 17 11330
mp 11300 11331 2506
mp 10019 11292 11332
mp 11258 11259 11333
mp 11212 11250 11334
mp 399 11164 2506
mp 11035 11335 11336
mp 11204 11205 11337
mp 606 11196 11338
mp 602 11339 2506
intro 11340
intro 11341
gen 11342
mp 1389 11175 11343
intro 11344
mp 1392 11174 11345
intro 11346
intro 11347
intro 11348
gen 11349
gen 11350
gen 11351
gen 11352
mp 1401 11016 11353
intro 11354
+ 0 1344
= 1343 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
+ 17 10174
= 11364 1298
imp 11365 89
all 11366
imp 11367 89
spec 11361 0 2506
+ 5 4976
= 11370 11018
spec 11366 1 2506
= 11364 1
+ 0 163
= 1 11374
= 11374 1
+ 0 3188
spec 3 3188 2506
= 11374 2
refl 11018
law 11380
subst 11379 70 3188 6004 11381
subst 11376 11377 3188 11378 11382
subst 11375 11018 3188 11383 11381
subst 7004 3188 11018 11384 6004
subst 1454 70 11018 11385 7019
= 11364 25
refl 11370
law 11388
subst 11387 4976 0 7012 11389
subst 11373 3236 5 3769 11390
subst 11373 5 11018 11386 11391
mp 11371 11372 11392
intro 11393
mp 11368 11369 11394
intro 11395
mp 11363 2506 11396
intro 11397
gen 11398
mp 1166 2506 11399
intro 11400
dne 11401
intro 11402
gen 11403
gen 11404
mp 1378 11355 11405
intro 11406
+ 127 4765
= 10011 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
+ 142 6850
= 10023 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
+ 500 10043
+ 255 7442
= 11424 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
* 391 757
+ 255 11433
= 11434 11416
imp 11435 89
all 11436
imp 11437 89
spec 11430 69 2506
* 500 69
+ 142 11440
* 500 70
+ 127 11442
= 11441 11443
spec 11436 70 2506
= 11434 1
* 8877 5
+ 142 11447
* 391 127
* 11449 17
+ 255 11450
= 11451 1
+ 255 8877
= 11453 1
= 10011 1
+ 127 9301
* 11449 5
+ 142 11457
= 11458 1
* 17 500
* 1 11460
+ 11461 127
* 391 163
+ 142 11463
= 1 11464
= 11464 1
+ 127 11461
spec 4492 11461 4493
= 11464 143
= 11463 1
* 500 3188
* 391 3191
= 11472 1
* 1 8877
* 5 11449
= 11475 59
spec 7460 17 7461
refl 11474
law 11478
subst 11476 8877 11460 11477 11479
* 1 500
* 11481 17
* 5 391
* 11483 1
* 5 6850
= 11484 11485
spec 85 500 9577
spec 11486 17 11487
* 4765 17
* 10022 127
= 11490 3225
spec 7460 1 7461
refl 11489
law 11493
subst 11491 4765 11481 11492 11494
= 1 11490
* 10022 1
* 391 59
= 11497 11498
* 10043 1
* 506 59
= 11500 11501
all 11502
spec 86 500 2506
spec 11503 1 11504
spec 11499 17 11505
subst 11496 11489 11471 11506 11494
subst 11473 11489 11482 11495 11507
subst 11473 11482 11474 11488 11508
subst 11473 11474 11461 11480 11509
= 11463 6850
refl 11442
law 11512
subst 11511 70 3188 6004 11513
subst 11470 11471 11461 11510 11514
refl 11443
law 11516
subst 11469 11442 11461 11515 11517
subst 11466 11467 11462 11468 11518
subst 11465 11443 11462 11519 11517
= 11458 143
= 11457 1
* 11460 1
* 2973 5
= 11524 1
* 17 11481
* 127 11483
= 11527 1
* 3188 500
spec 9606 500 9607
* 70 500
* 163 391
= 11532 7459
refl 11531
law 11534
subst 11533 70 3188 6004 11535
= 1 11532
spec 9477 500 9617
subst 11537 11531 11526 11538 11535
subst 11528 11531 11529 11536 11539
subst 11528 11529 11461 11530 11540
* 17 4765
* 127 10022
= 11543 701
refl 11542
law 11545
subst 11544 4765 11481 11492 11546
* 2973 1
* 127 6850
= 11548 11549
spec 9615 500 9616
spec 11550 1 11551
subst 11525 11542 11526 11547 11552
subst 11525 11526 11461 11541 11553
= 11457 64
refl 9301
law 11556
subst 11555 8877 11460 11477 11557
subst 11522 11523 11461 11554 11558
refl 11456
law 11560
subst 11521 9301 11461 11559 11561
subst 11459 11467 11462 11468 11562
subst 11459 11462 11443 11520 11563
+ 142 64
= 10011 11565
= 1 11449
refl 8877
law 11568
subst 11567 8877 255 2506 11569
refl 1312
law 11571
subst 11566 255 8877 11570 11572
subst 11455 11456 11443 11564 11573
subst 11454 1312 11443 11574 2506
+ 255 3188
= 11451 11576
refl 11448
law 11578
subst 11577 8877 255 2506 11579
subst 11452 1310 11443 11575 11580
* 5 11460
+ 11582 142
= 1 11451
+ 142 11582
spec 4176 11582 4177
= 11451 4174
= 11450 1
* 11460 5
* 2973 17
= 11590 1
* 5 500
* 17 11592
* 17 391
* 127 11594
= 11595 1
* 3298 500
= 9599 9622
spec 9478 17 9479
spec 11598 500 11599
* 69 500
* 757 391
= 11602 7459
refl 11601
law 11604
subst 11603 69 3298 8853 11605
= 1 11602
= 1533 9554
spec 9615 5 9616
spec 11608 500 11609
subst 11607 11601 11593 11610 11605
subst 11596 11601 11597 11606 11611
subst 11596 11597 11582 11600 11612
* 17 4764
* 391 17
* 127 11615
= 11616 701
spec 7460 5 7461
refl 11614
law 11619
subst 11617 4764 11592 11618 11620
spec 11550 5 11551
subst 11591 11614 11593 11621 11622
subst 11591 11593 11582 11613 11623
= 11450 3188
refl 11447
law 11626
subst 11625 8877 11460 11477 11627
subst 11588 11589 11582 11624 11628
subst 11587 11447 11582 11629 11579
subst 11452 11585 11583 11586 11630
subst 11584 11448 11583 11631 11579
= 11434 4174
= 11433 1
* 500 3298
* 391 1575
= 11636 1
* 5 8877
* 17 11449
= 11639 70
refl 11638
law 11641
subst 11640 8877 11460 11477 11642
* 11592 17
* 11594 1
* 17 6850
= 11645 11646
spec 9478 500 9479
spec 11647 17 11648
* 4764 17
* 11615 127
= 11651 3225
refl 11650
law 11653
subst 11652 4764 11592 11618 11654
= 1 11651
* 11615 1
* 391 70
= 11657 11658
spec 11503 5 11504
spec 11659 17 11660
subst 11656 11650 11635 11661 11654
subst 11637 11650 11644 11655 11662
subst 11637 11644 11638 11649 11663
subst 11637 11638 11582 11643 11664
= 11433 6850
refl 11440
law 11667
subst 11666 69 3298 8853 11668
subst 11634 11635 11582 11665 11669
refl 11441
law 11671
subst 11633 11440 11582 11670 11672
subst 11446 11585 11583 11586 11673
subst 11446 11583 11448 11632 11674
subst 11446 11448 11443 11581 11675
mp 11444 11445 11676
intro 11677
mp 11438 11439 11678
intro 11679
mp 11432 2506 11680
intro 11681
gen 11682
mp 1315 2506 11683
intro 11684
dne 11685
mp 11423 2506 11686
intro 11687
gen 11688
mp 1318 2506 11689
intro 11690
dne 11691
mp 11415 2506 11692
intro 11693
gen 11694
mp 1368 2506 11695
intro 11696
dne 11697
intro 11698
intro 11699
gen 11700
gen 11701
gen 11702
gen 11703
mp 1375 11407 11704
intro 11705
spec 10017 1 2506
= 1345 1343
spec 10005 5 2506
+ 142 4747
= 1 11710
refl 1343
law 11712
subst 11711 1343 1345 2506 11713
mp 11708 11709 11714
intro 11715
mp 10007 11707 11716
intro 11717
mp 10019 2506 11718
intro 11719
gen 11720
mp 1348 2506 11721
intro 11722
dne 11723
mp 10010 2506 11724
intro 11725
gen 11726
mp 1351 2506 11727
intro 11728
dne 11729
intro 11730
gen 11731
gen 11732
gen 11733
mp 1365 11706 11734
intro 11735
= 11116 11408
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
= 11301 11416
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
+ 391 10043
= 11751 11425
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
* 555 5
+ 506 11759
+ 500 8297
= 11760 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
* 506 148
+ 391 11769
= 11770 11425
imp 11771 89
all 11772
imp 11773 89
spec 11766 150 2506
* 391 150
+ 500 11776
* 391 25
+ 142 11778
= 11777 11779
spec 11772 25 2506
= 11770 1
+ 500 11449
+ 11783 10022
* 506 142
+ 391 11785
* 506 17
+ 11786 11787
= 11788 1
+ 255 11615
+ 11790 10022
+ 500 10498
+ 11792 11787
= 11793 1
+ 10023 11615
+ 500 11787
+ 11796 10498
= 11797 1
+ 11416 11615
+ 255 10043
+ 11800 10498
= 11801 1
+ 11594 142
+ 7459 11803
* 506 150
+ 255 11805
= 1 11806
= 11806 1
+ 7459 11594
+ 142 11809
* 5 506
* 127 506
+ 11811 11812
+ 255 11813
= 11814 1
+ 142 11594
+ 7459 11816
+ 255 11812
+ 11811 11818
+ 11811 1
= 11819 11820
spec 4176 11594 4177
refl 11817
law 11823
subst 11821 11816 11803 11822 11824
+ 255 11820
+ 11811 4174
= 11826 11827
spec 4189 7459 4190
spec 11828 11594 11829
subst 11815 11817 11804 11825 11830
= 11806 4174
= 11805 1
* 391 42
+ 5 127
* 506 11835
= 11836 1
+ 6850 11615
+ 10043 10498
= 11839 1
+ 7459 11615
+ 11811 10498
= 11842 11820
* 1 506
= 7442 11844
spec 66 391 2506
spec 11845 17 11846
refl 11841
law 11848
subst 11843 11615 11594 11847 11849
+ 1 10498
= 11839 11851
spec 11845 1 11846
refl 11838
law 11854
subst 11852 6850 7459 11853 11855
subst 11840 11841 11809 11850 11856
* 506 8
+ 10043 7442
= 11858 11859
* 555 8
+ 11759 8297
= 11861 11862
all 11863
spec 74 391 2506
spec 11864 1 11865
spec 11860 17 11866
subst 11837 11838 11809 11857 11867
= 11805 7442
spec 3203 1 3204
refl 11778
law 11871
subst 11869 25 42 11870 11872
subst 11833 11834 11809 11868 11873
refl 11779
law 11875
subst 11832 11778 11809 11874 11876
subst 11808 11810 11804 11831 11877
subst 11807 11779 11804 11878 11876
+ 7459 142
+ 11880 11594
+ 11811 255
+ 11882 11812
= 11883 1
+ 11882 1
= 11885 11827
* 17 555
+ 11887 5
+ 11888 1
+ 11887 8
= 11889 11890
all 11891
spec 23 7459 2506
spec 11892 142 11893
spec 11886 11594 11894
subst 11884 11817 11804 11825 11895
+ 11880 11615
+ 11882 10498
= 11898 11885
refl 11897
law 11900
subst 11899 11615 11594 11847 11901
= 11801 11851
= 11800 1
+ 142 7459
spec 4176 7459 4177
= 11800 4174
refl 11416
law 11908
subst 11907 6850 7459 11853 11909
subst 11904 11905 11880 11906 11910
refl 11799
law 11912
subst 11903 11416 11880 11911 11913
subst 11802 11897 11881 11902 11914
subst 11802 11881 11804 11896 11915
subst 11802 11804 11779 11879 11916
= 11797 11851
refl 11795
law 11919
subst 11918 10023 11416 2506 11920
subst 11798 11799 11779 11917 11921
+ 11594 255
+ 11483 11923
= 1 11797
+ 11483 255
+ 11926 11594
* 17 506
+ 11928 500
+ 11929 11812
= 11930 1
+ 255 11594
+ 11483 11932
+ 500 11812
+ 11928 11934
+ 11928 1
= 11935 11936
+ 1 500
= 4186 11938
spec 15 255 2506
spec 11939 11594 11940
refl 11933
law 11942
subst 11937 11932 11923 11941 11943
+ 11929 1
+ 11928 4186
= 11945 11946
* 127 555
+ 11948 5
+ 11949 1
+ 11948 8
= 11950 11951
all 11952
spec 23 11483 2506
spec 11953 255 11954
spec 11947 11594 11955
subst 11931 11933 11924 11944 11956
+ 11926 11615
+ 11929 10498
= 11959 11945
refl 11958
law 11961
subst 11960 11615 11594 11847 11962
= 11796 1
+ 255 11483
spec 11939 11483 11940
= 11796 4186
spec 11845 5 11846
refl 10023
law 11969
subst 11967 10022 11483 11968 11970
subst 11964 11965 11926 11966 11971
subst 11918 10023 11926 11972 11920
subst 11798 11958 11927 11963 11973
subst 11798 11927 11924 11957 11974
subst 11925 11795 11924 11975 11920
+ 11923 11483
+ 11812 500
+ 11978 11928
= 11979 1
+ 11594 11926
+ 11812 11936
+ 11812 1
+ 11928 11983
= 11982 11984
* 142 555
+ 11986 8
+ 11986 1
+ 5 11988
= 11987 11989
all 11990
spec 34 11594 2506
spec 11991 11483 11992
spec 11985 255 11993
+ 11594 11965
+ 500 11928
+ 11812 11996
= 11997 11983
refl 11995
law 11999
subst 11998 11965 11926 11966 12000
+ 11978 1
+ 11812 4186
= 12002 12003
+ 11986 5
+ 12005 1
= 12006 11987
all 12007
spec 23 11594 2506
spec 12008 255 12009
spec 12004 11483 12010
subst 11980 11995 11981 12001 12011
subst 11980 11981 11924 11994 12012
+ 11923 10022
+ 11978 11787
= 12015 12002
refl 12014
law 12017
subst 12016 10022 11483 11968 12018
+ 1 11787
= 11793 12020
= 11792 1
= 11792 4186
refl 11790
law 12024
subst 12023 11615 11594 11847 12025
subst 12022 11932 11923 11941 12026
refl 11791
law 12028
subst 12021 11790 11923 12027 12029
subst 11794 12014 11977 12019 12030
subst 11794 11977 11924 12013 12031
subst 11794 11924 11795 11976 12032
subst 11794 11795 11779 11922 12033
= 11788 12020
refl 11784
law 12036
subst 12035 11783 11790 2506 12037
subst 11789 11791 11779 12034 12038
+ 2973 500
+ 11483 12040
= 1 11788
+ 12040 11483
* 142 506
+ 12044 391
+ 12045 11928
= 12046 1
+ 11483 500
+ 2973 12048
+ 12044 11936
+ 12044 1
+ 11928 12051
= 12050 12052
+ 2965 8
+ 2965 1
+ 5 12055
= 12054 12056
all 12057
spec 34 2973 2506
spec 12058 11483 12059
spec 12053 500 12060
+ 500 11483
+ 2973 12062
+ 391 11928
+ 12044 12064
= 12065 12051
+ 391 1
+ 1 391
= 12067 12068
spec 15 500 2506
spec 12069 11483 12070
refl 12063
law 12072
subst 12066 12062 12048 12071 12073
+ 12045 1
+ 12044 12067
= 12075 12076
+ 2965 5
+ 12078 1
= 12079 12054
all 12080
spec 23 2973 2506
spec 12081 500 12082
spec 12077 11483 12083
subst 12047 12063 12049 12074 12084
subst 12047 12049 12041 12061 12085
+ 12040 10022
+ 12045 11787
= 12088 12075
refl 12087
law 12090
subst 12089 10022 11483 11968 12091
= 11786 1
+ 500 2973
spec 12069 2973 12070
= 11786 12067
spec 11845 127 11846
refl 11783
law 12098
subst 12096 11449 2973 12097 12099
subst 12093 12094 12040 12095 12100
subst 12035 11783 12040 12101 12037
subst 11789 12087 12043 12092 12102
subst 11789 12043 12041 12086 12103
subst 12042 11784 12041 12104 12037
+ 11483 2973
+ 500 12106
+ 11928 12044
+ 391 12108
= 12109 1
+ 11483 12094
+ 391 12044
+ 11928 12112
= 12113 11936
refl 12111
law 12115
subst 12114 12094 12040 12095 12116
+ 391 11936
+ 11928 12067
= 12118 12119
+ 506 8
+ 506 1
+ 5 12122
= 12121 12123
all 12124
spec 34 500 2506
spec 12125 11483 12126
spec 12120 2973 12127
subst 12110 12111 12041 12117 12128
= 11770 12067
= 11769 1
* 391 11835
* 506 4161
= 12133 1
+ 10022 11449
+ 11787 11785
= 12136 1
+ 11483 11449
+ 11928 11785
= 12139 11936
refl 12138
law 12141
subst 12140 11449 2973 12097 12142
+ 1 11785
= 12136 12144
refl 12135
law 12146
subst 12145 10022 11483 11968 12147
subst 12137 12138 12106 12143 12148
* 506 25
+ 11787 7442
= 12150 12151
spec 11864 5 11865
spec 12152 127 12153
subst 12134 12135 12106 12149 12154
= 11769 7442
spec 4492 5 4493
refl 11776
law 12158
subst 12156 150 11835 12157 12159
subst 12131 12132 12106 12155 12160
refl 11777
law 12162
subst 12130 11776 12106 12161 12163
subst 11782 12107 12041 12129 12164
subst 11782 12041 11784 12105 12165
subst 11782 11784 11779 12039 12166
mp 11780 11781 12167
intro 12168
mp 11774 11775 12169
intro 12170
mp 11768 2506 12171
intro 12172
gen 12173
mp 11419 2506 12174
intro 12175
dne 12176
mp 11758 2506 12177
intro 12178
gen 12179
mp 11422 2506 12180
intro 12181
dne 12182
mp 11750 2506 12183
intro 12184
gen 12185
mp 1315 2506 12186
intro 12187
dne 12188
mp 11743 2506 12189
intro 12190
gen 12191
mp 1318 2506 12192
intro 12193
dne 12194
intro 12195
intro 12196
gen 12197
gen 12198
gen 12199
gen 12200
mp 1341 11736 12201
intro 12202
+ 127 161
= 1344 12204
imp 12205 89
all 12206
imp 12207 89
= 1344 161
imp 12209 89
all 12210
imp 12211 89
= 1311 4247
imp 12213 89
all 12214
imp 12215 89
imp 12216 5566
imp 2829 12217
= 4765 18
imp 12219 89
all 12220
imp 12221 89
imp 12222 5689
imp 6830 12223
all 12224
spec 1295 127 2506
spec 12225 17 12226
spec 12218 163 12227
= 163 163
spec 12210 5 2506
refl 163
law 12231
mp 12229 12230 12232
intro 12233
mp 12212 12228 12234
= 701 1297
spec 12206 1 2506
= 1342 1
= 1 12204
refl 1297
law 12240
subst 12239 1297 1298 2506 12241
+ 0 1342
= 1 12243
= 12243 1
+ 0 3225
spec 3 3225 2506
= 12243 2
refl 1298
law 12249
subst 12248 701 3225 9583 12250
subst 12245 12246 3225 12247 12251
subst 12244 1298 3225 12252 12250
subst 12238 3225 1298 12253 9583
subst 12238 1298 1297 12242 12254
mp 12236 12237 12255
intro 12256
mp 12208 12235 12257
mp 1369 2506 12258
intro 12259
gen 12260
mp 1301 2506 12261
intro 12262
dne 12263
mp 705 2506 12264
intro 12265
gen 12266
mp 1304 2506 12267
intro 12268
dne 12269
intro 12270
gen 12271
gen 12272
mp 1308 12203 12273
intro 12274
= 701 2398
imp 12276 89
all 12277
imp 12278 89
= 1344 18
imp 12280 89
all 12281
imp 12282 89
imp 12283 9238
imp 8843 12284
= 1311 18
imp 12286 89
all 12287
imp 12288 89
imp 12289 2829
imp 6189 12290
all 12291
spec 1290 17 2506
spec 12292 1 12293
spec 12285 5 12294
mp 1171 12295 2506
subst 9238 8 13 5376 2506
mp 12279 12296 12297
intro 12298
intro 12299
gen 12300
gen 12301
gen 12302
mp 1296 12275 12303
intro 12304
= 1311 127
imp 12306 89
all 12307
imp 12308 89
+ 1721 1
= 12310 142
imp 12311 89
all 12312
imp 12313 89
spec 102 142 2506
subst 6830 0 17 5067 12315
intro 12316
= 128 0
imp 12318 89
all 12319
imp 12320 89
spec 1195 17 2506
+ 2307 1
+ 0 142
= 12323 12324
imp 12325 89
all 12326
imp 12327 89
+ 0 5
= 4248 12329
imp 12330 89
all 12331
imp 12332 89
= 143 0
imp 12334 89
all 12335
imp 12336 89
imp 12333 12337
+ 856 1
= 12339 18
imp 12340 89
all 12341
imp 12342 89
imp 12343 6972
all 12344
spec 181 17 2506
spec 12345 0 12346
spec 12338 127 12347
= 12310 12324
imp 12349 89
all 12350
imp 12351 89
= 12323 1721
imp 12353 89
all 12354
imp 12355 89
+ 2342 1
= 12357 7072
imp 12358 89
all 12359
imp 12360 89
+ 7072 1
= 12362 5
imp 12363 89
all 12364
imp 12365 89
= 12357 5
imp 12367 89
all 12368
imp 12369 89
imp 12366 12370
imp 12361 12371
+ 0 127
+ 255 500
+ 12374 1
= 12375 17
imp 12376 89
all 12377
imp 12378 89
= 12375 5
imp 12380 89
all 12381
imp 12382 89
imp 123 12383
imp 12379 12384
all 12385
+ 17 127
spec 140 12387 2506
spec 12386 2134 12388
spec 12372 12373 12389
= 12387 2134
= 2307 1
imp 12392 12370
spec 125 12387 2506
spec 12393 2134 12394
= 1 1721
spec 4492 17 4493
refl 2134
law 12398
subst 12396 2134 12387 12397 12399
mp 12391 12395 12400
mp 12356 12390 12401
= 143 12324
imp 12403 89
all 12404
imp 12405 89
= 12362 255
imp 12407 89
all 12408
imp 12409 89
imp 6976 12366
imp 12410 12411
+ 7916 1
= 12413 17
imp 12414 89
all 12415
imp 12416 89
= 12413 5
imp 12418 89
all 12419
imp 12420 89
imp 123 12421
imp 12417 12422
all 12423
spec 140 2134 2506
spec 12424 127 12425
spec 12412 12373 12426
mp 12314 12427 2506
= 127 12373
= 142 1
imp 12430 6976
spec 125 127 2506
spec 12431 12373 12432
= 1 12324
spec 3 127 2506
refl 12373
law 12436
subst 12434 12373 127 12435 12437
mp 12429 12433 12438
mp 12406 12428 12439
mp 12352 12402 12440
mp 12328 12348 12441
mp 12321 12322 12442
mp 1221 12317 12443
intro 12444
= 10438 142
imp 12446 89
all 12447
imp 12448 89
= 12310 1309
imp 12450 89
all 12451
imp 12452 89
= 12362 8877
imp 12454 89
all 12455
imp 12456 89
+ 8877 1
= 12458 5
imp 12459 89
all 12460
imp 12461 89
imp 12462 12366
imp 12457 12463
spec 12424 1344 12425
spec 12464 127 12465
= 2134 1344
= 1721 1
imp 12468 12366
spec 125 2134 2506
spec 12469 1344 12470
= 1 1309
refl 1344
law 12473
subst 12472 1344 2134 2506 12474
mp 12467 12471 12475
mp 12453 12466 12476
= 10228 142
imp 12478 89
all 12479
imp 12480 89
= 10438 4747
imp 12482 89
all 12483
imp 12484 89
* 500 127
= 12458 12486
imp 12487 89
all 12488
imp 12489 89
+ 12486 1
= 12491 5
imp 12492 89
all 12493
imp 12494 89
imp 12495 12462
imp 12490 12496
+ 11449 1
= 12498 17
imp 12499 89
all 12500
imp 12501 89
= 12498 5
imp 12503 89
all 12504
imp 12505 89
imp 123 12506
imp 12502 12507
all 12508
spec 140 1344 2506
spec 12509 1342 12510
spec 12497 127 12511
= 4174 255
imp 12513 89
all 12514
imp 12515 89
= 4186 500
imp 12517 89
all 12518
imp 12519 89
= 12458 4764
imp 12521 89
all 12522
imp 12523 89
imp 123 12524
imp 12520 12525
= 12067 391
imp 12527 89
all 12528
imp 12529 89
+ 11615 1
= 12531 10022
imp 12532 89
all 12533
imp 12534 89
imp 123 12535
imp 12530 12536
all 12537
= 12122 127
imp 12539 89
all 12540
imp 12541 89
+ 11787 1
= 12543 163
imp 12544 89
all 12545
imp 12546 89
imp 123 12547
imp 12542 12548
all 12549
all 12550
spec 172 142 2506
spec 12551 142 12552
spec 12538 1 12553
spec 12526 5 12554
spec 107 142 2506
mp 12516 12555 12556
imp 735 727
spec 221 5 2506
spec 12558 1 12559
mp 215 12560 2506
mp 219 12557 12561
mp 12485 12512 12562
= 1342 127
= 4747 1
imp 12565 12495
spec 125 1342 2506
spec 12566 127 12567
mp 12564 12568 2506
mp 12481 12563 12569
mp 12449 12477 12570
mp 12314 12445 12571
mp 12309 2506 12572
intro 12573
= 4765 142
imp 12575 89
all 12576
imp 12577 89
spec 12576 1 2506
= 10003 1721
+ 1 4764
= 12581 4491
= 4764 142
imp 12582 12583
+ 1 11615
= 12585 13
= 11615 5
imp 12586 12587
all 12588
spec 46 1311 2506
spec 12589 127 12590
spec 12584 142 12591
= 11116 1
+ 12486 4764
= 12594 1
* 500 150
= 12596 1
= 12596 4765
refl 4760
law 12599
subst 12598 25 5 2506 12600
subst 12597 1309 1721 2506 12601
= 1 12596
* 500 128
+ 12486 4765
= 12604 12605
* 391 8
+ 10022 6850
= 12607 12608
all 12609
spec 74 255 2506
spec 12610 17 12611
spec 12606 1 12612
subst 12603 4760 4761 12613 12600
subst 12595 4760 1721 12602 12614
= 11116 12581
= 1 12486
refl 4747
law 12618
subst 12617 4747 142 2506 12619
refl 10003
law 12621
subst 12616 142 4747 12620 12622
subst 12593 4761 1721 12615 12623
mp 12580 12592 12624
mp 12306 12579 12625
intro 12626
mp 12578 2506 12627
intro 12628
gen 12629
mp 122 2506 12630
intro 12631
dne 12632
mp 12309 2506 12633
intro 12634
mp 215 12574 12635
intro 12636
dne 12637
mp 12309 2506 12638
intro 12639
gen 12640
mp 4732 2506 12641
intro 12642
dne 12643
mp 8843 2506 12644
intro 12645
gen 12646
mp 704 2506 12647
intro 12648
dne 12649
intro 12650
intro 12651
gen 12652
gen 12653
gen 12654
mp 1291 12305 12655
intro 12656
mp 1266 2506 2506
intro 12658
intro 12659
mp 1268 2506 12660
intro 12661
dne 12662
mp 731 2506 2506
intro 12664
intro 12665
mp 1265 12663 12666
intro 12667
dne 12668
mp 731 2506 12669
mp 1268 2506 11167
intro 12671
dne 12672
mp 399 2506 12673
imp 606 399
imp 602 12675
all 12676
imp 12677 89
imp 8897 12678
imp 12679 89
imp 12680 89
imp 4692 12681
mp 12680 2506 2506
intro 12683
intro 12684
mp 12682 2506 12685
intro 12686
dne 12687
mp 12677 2506 2506
intro 12689
intro 12690
mp 12679 12688 12691
intro 12692
dne 12693
spec 12676 1 12694
mp 606 12695 2506
mp 399 12696 2506
intro 12697
intro 12698
gen 12699
mp 1272 12674 12700
intro 12701
mp 1275 12670 12702
intro 12703
intro 12704
gen 12705
gen 12706
gen 12707
mp 1282 12657 12708
intro 12709
imp 1235 89
all 12711
imp 12712 89
imp 10224 89
all 12714
imp 12715 89
spec 12714 1 2506
imp 1411 10224
imp 1452 10251
all 12719
imp 10344 10277
all 12721
all 12722
spec 1239 127 2506
spec 12723 17 12724
spec 12720 5 12725
spec 12718 1 12726
mp 1211 12727 2506
mp 1235 12717 12728
intro 12729
mp 12716 2506 12730
intro 12731
gen 12732
mp 1213 2506 12733
intro 12734
dne 12735
mp 12713 2506 12736
intro 12737
gen 12738
mp 1216 10903 12739
intro 12740
dne 12741
mp 1258 2506 12742
intro 12743
= 5 5
imp 206 12745
+ 59 17
= 12747 17
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 201 12752
imp 12753 89
imp 692 12754
imp 12755 89
imp 12746 12756
imp 12757 89
spec 1256 5 2506
intro 4128
mp 12746 2506 12760
mp 12755 12761 10969
intro 12762
mp 12758 12759 12763
intro 12764
mp 1258 2506 12765
intro 12766
mp 207 12744 12767
intro 12768
dne 12769
gen 12770
gen 12771
mp 1260 12710 12772
intro 12773
mp 1223 2506 11002
mp 819 2506 10996
spec 1226 5 2506
mp 1210 2506 10359
intro 12778
dne 12779
mp 1208 12777 12780
intro 12781
mp 1228 12776 12782
intro 12783
intro 12784
mp 1232 12775 12785
intro 12786
intro 12787
gen 12788
gen 12789
gen 12790
gen 12791
mp 1240 12774 12792
intro 12793
spec 746 1 2506
mp 692 12795 2506
imp 10135 89
all 12797
imp 12798 89
imp 10148 89
all 12800
imp 12801 89
subst 1242 5 208 2506 4128
= 7 183
imp 12804 89
all 12805
imp 12806 89
+ 10706 5
= 12808 142
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 12807 12813
imp 12814 89
imp 12815 89
all 12816
spec 487 1 2506
spec 486 17 12818
+ 3101 1
= 12820 255
imp 12821 89
imp 9777 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
= 7 256
imp 12831 89
all 12832
imp 12833 89
+ 261 1
= 12835 500
imp 12836 89
imp 12834 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
spec 12843 1 2506
imp 280 12810
imp 12847 89
spec 12825 5 2506
mp 280 2506 2506
mp 12809 12850 2506
intro 12851
mp 12848 12849 12852
intro 12853
mp 12827 12846 12854
intro 12855
mp 12845 2506 12856
intro 12857
gen 12858
mp 12811 2506 12859
intro 12860
dne 12861
intro 12862
mp 12812 2506 2506
intro 12864
intro 12865
mp 12814 2506 12866
intro 12867
dne 12868
mp 12812 12863 12869
intro 12870
mp 12807 2506 2506
intro 12872
intro 12873
mp 12814 2506 12874
intro 12875
dne 12876
mp 12807 12871 12877
intro 12878
mp 12815 12879 2506
mp 12830 2506 12880
intro 12881
gen 12882
mp 12817 12819 12883
intro 12884
dne 12885
subst 12802 208 5 12803 12886
mp 12799 2506 12887
intro 12888
gen 12889
mp 211 12796 12890
intro 12891
dne 12892
intro 12893
gen 12894
gen 12895
mp 1220 12794 12896
intro 12897
mp 102 2506 9412
spec 92 1 2506
mp 92 2506 12900
intro 2506
intro 12902
gen 12903
mp 1199 12901 12904
intro 12905
mp 1202 12899 12906
intro 12907
gen 12908
mp 1206 12898 12909
intro 12910
spec 229 1 2506
spec 228 0 12912
mp 1194 12913 2506
mp 112 12914 6994
intro 12915
gen 12916
mp 1196 12911 12917
intro 12918
intro 9119
intro 12920
gen 12921
intro 12922
gen 12923
gen 12924
mp 1191 12919 12925
intro 12926
imp 2829 1167
imp 11115 12928
spec 1175 1 2506
spec 1174 127 12930
spec 12929 17 12931
mp 606 12932 2506
mp 1369 12933 2506
mp 399 4710 12934
mp 731 12935 2506
intro 12936
intro 12937
gen 12938
intro 12939
intro 12940
gen 12941
gen 12942
gen 12943
mp 1186 12927 12944
intro 12945
= 9588 17
spec 12307 59 2506
* 255 69
= 12949 1
* 4747 5
= 12951 1
= 12951 64
refl 9340
law 12954
subst 12953 1342 127 2506 12955
subst 12952 701 17 2506 12956
= 1 12951
* 255 70
= 9295 12959
* 4764 1
* 500 59
= 12961 12962
all 12963
spec 86 142 2506
spec 12964 5 12965
spec 12960 1 12966
subst 12958 9340 9588 12967 12955
subst 12950 9340 17 12957 12968
mp 12947 12948 12969
intro 12970
mp 12309 2506 12971
intro 12972
gen 12973
mp 704 2506 12974
intro 12975
dne 12976
mp 8843 2506 12977
intro 12978
gen 12979
mp 704 2506 12980
intro 12981
dne 12982
intro 12983
intro 12984
gen 12985
gen 12986
gen 12987
mp 1176 12946 12988
intro 12989
= 6805 1125
imp 12991 89
all 12992
imp 12993 89
+ 1130 253
= 17 12995
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 12994 13000
imp 13001 89
imp 13002 89
imp 1122 13003
imp 13004 89
imp 13005 89
imp 386 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 1972 1958
imp 13015 89
imp 13016 89
imp 386 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 2073 119
imp 13025 13026
= 254 4023
imp 13028 89
all 13029
imp 13030 89
+ 4028 142
= 17 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 13031 13037
imp 13038 89
imp 13039 89
imp 5155 13040
imp 13041 89
imp 13042 89
imp 386 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 5166 119
imp 13051 13052
all 13053
imp 6669 638
imp 13055 89
imp 13056 89
imp 386 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 6680 119
imp 13065 13066
all 13067
all 13068
spec 654 127 2506
spec 13069 183 13070
spec 13054 1 13071
spec 13027 6 13072
mp 1150 13073 2506
imp 659 3962
all 13075
= 1080 1944
imp 13077 89
all 13078
imp 13079 89
+ 1949 276
= 17 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 13080 13086
imp 13087 89
imp 13088 89
imp 1972 13089
imp 13090 89
imp 13091 89
imp 386 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13076 13100
imp 5531 13101
imp 505 2476
all 13103
all 13104
imp 13105 1093
imp 13106 89
imp 13107 89
imp 386 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 403 13116
imp 3458 13117
all 13118
spec 1108 127 2506
spec 13119 17 13120
spec 13102 5 13121
mp 649 13122 2506
mp 609 13123 2506
mp 13014 13074 13124
intro 13125
mp 1152 2506 13126
imp 1122 3922
imp 13128 89
imp 13129 89
imp 386 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
spec 13027 5 13072
mp 1150 13139 2506
imp 13076 89
imp 13141 2073
imp 5531 13142
imp 13105 539
imp 13144 89
imp 13145 89
imp 386 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 423 13154
imp 3458 13155
all 13156
spec 1077 127 2506
spec 13157 17 13158
spec 13143 5 13159
mp 649 13160 2506
mp 611 13161 2506
mp 13138 13140 13162
intro 13163
mp 1154 13127 13164
intro 13165
intro 13166
intro 13167
gen 13168
gen 13169
gen 13170
gen 13171
mp 1163 12990 13172
intro 13173
imp 550 89
all 13175
imp 13176 89
imp 1112 13177
all 13178
imp 468 89
all 13180
imp 13181 89
ind 1112
spec 13180 0 2506
spec 683 1 2506
mp 683 13184 13185
intro 13186
mp 13182 13183 13187
imp 1150 89
all 13189
imp 13190 89
spec 13189 1 2506
imp 611 1150
imp 598 13193
imp 505 1888
all 13195
all 13196
imp 13197 539
imp 13198 89
imp 13199 89
imp 386 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 663 13208
imp 3402 13209
all 13210
spec 1077 17 2506
spec 13211 5 13212
spec 13194 1 13213
mp 1070 13214 2506
mp 1073 13215 2506
mp 550 13192 13216
intro 13217
mp 13191 2506 13218
intro 13219
spec 13189 208 2506
= 1080 1125
imp 13222 89
all 13223
imp 13224 89
+ 1130 276
= 17 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13225 13231
imp 13232 89
imp 13233 89
imp 1122 13234
imp 13235 89
imp 13236 89
imp 386 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 609 13245
imp 598 13246
imp 13197 1093
imp 13248 89
imp 13249 89
imp 386 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 661 13258
imp 3402 13259
all 13260
spec 1108 17 2506
spec 13261 5 13262
spec 13247 1 13263
mp 1070 13264 2506
mp 1072 13265 2506
mp 1104 13221 13266
intro 13267
mp 13191 2506 13268
intro 13269
mp 1073 13220 13270
intro 13271
dne 13272
mp 13191 2506 13273
intro 13274
gen 13275
mp 1111 2506 13276
intro 13277
dne 13278
intro 13279
gen 13280
mp 13179 13188 13281
gen 13282
mp 1114 13174 13283
intro 13284
+ 1123 1
= 13286 1944
imp 13287 89
all 13288
imp 13289 89
+ 1949 256
= 17 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13290 13296
imp 13297 89
imp 13298 89
imp 1972 13299
imp 13300 89
imp 13301 89
imp 386 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
= 7 781
imp 13311 89
all 13312
imp 13313 89
* 1 781
+ 13315 5
= 500 13316
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 13314 13321
imp 13322 89
imp 13323 322
imp 1938 13324
all 13325
all 13326
imp 13327 89
imp 13298 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
imp 903 322
imp 4017 13336
all 13337
all 13338
imp 13339 89
imp 4036 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
= 555 991
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 989 13353
imp 13354 89
imp 13355 322
imp 983 13356
all 13357
all 13358
imp 13359 89
imp 979 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
all 13368
all 13369
spec 1014 5 2506
spec 13370 1 13371
spec 1012 276 13372
spec 13348 183 13373
+ 1942 1
= 13375 4023
imp 13376 89
all 13377
imp 13378 89
+ 4028 501
= 17 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13379 13385
imp 13386 89
imp 13387 89
imp 5155 13388
imp 13389 89
imp 13390 89
imp 386 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
+ 4021 1
= 13400 7139
imp 13401 89
all 13402
imp 13403 89
+ 7144 1115
= 17 13405
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 13404 13410
imp 13411 89
imp 13412 89
imp 7136 13413
imp 13414 89
imp 13415 89
imp 386 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 7505 13298
= 7181 1944
imp 13426 89
all 13427
imp 13428 89
+ 1949 255
= 17 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13429 13435
imp 13436 89
imp 7506 13437
imp 13438 89
imp 13425 13439
imp 13440 89
= 127 379
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 377 13446
imp 13447 89
= 255 315
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 313 13453
imp 13454 89
= 255 414
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 412 13460
imp 13461 89
imp 2469 13462
= 255 428
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 427 13468
imp 13469 89
imp 2471 13470
imp 13471 89
imp 13463 13472
imp 13473 89
imp 13455 13474
imp 4017 13475
all 13476
all 13477
= 127 13380
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13379 13483
imp 13484 89
imp 13485 89
imp 13478 13486
imp 13487 89
imp 13488 89
imp 13448 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
spec 13422 5 2506
spec 13492 1 2506
s 3208
= 371 13497
imp 13498 89
all 13499
imp 13500 89
* 1 13497
+ 13502 0
= 142 13503
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 13501 13508
imp 13509 89
= 371 501
imp 13511 89
all 13512
imp 13513 89
= 371 1115
imp 13515 89
all 13516
imp 13517 89
* 51 142
s 13519
= 7 13520
imp 13521 89
all 13522
imp 13523 89
* 1 13520
+ 13525 5
= 255 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 13524 13531
imp 13532 89
s 3206
= 7 13534
imp 13535 89
all 13536
imp 13537 89
* 1 13534
+ 13539 5
= 127 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 13538 13545
imp 13546 89
imp 13533 13547
imp 13518 13548
spec 13326 0 2506
spec 13549 0 13550
spec 475 255 2506
mp 13514 13551 13552
mp 13510 13553 2506
mp 386 2506 13554
= 5 391
imp 13556 89
* 406 255
s 13558
= 405 13559
imp 13560 89
all 13561
imp 13562 89
* 1 13559
+ 13564 6
= 500 13565
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
imp 13563 13570
imp 13571 89
= 6777 1934
imp 13573 89
all 13574
imp 13575 89
= 1080 4013
imp 13577 89
all 13578
imp 13579 89
* 1079 500
s 13581
= 7 13582
imp 13583 89
all 13584
imp 13585 89
* 1 13582
+ 13587 5
= 391 13588
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 13586 13593
imp 13594 89
* 1079 142
s 13596
= 7 13597
imp 13598 89
all 13599
imp 13600 89
* 1 13597
+ 13602 5
= 255 13603
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 13601 13608
imp 13609 89
imp 13595 13610
imp 13580 13611
imp 998 13323
imp 7133 13613
all 13614
spec 13615 6 2506
spec 13612 208 13616
= 1080 6
imp 13618 89
all 13619
imp 13620 89
imp 6922 13621
spec 190 6 2506
spec 13622 391 13623
mp 1830 13624 2506
mp 13576 13617 13625
imp 1881 13572
= 7 13559
imp 13628 89
all 13629
imp 13630 89
+ 13564 5
= 500 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 13631 13637
imp 13638 89
imp 1883 13639
imp 13640 89
imp 13627 13641
* 276 500
s 13643
= 7 13644
imp 13645 89
all 13646
imp 13647 89
* 1 13644
+ 13649 5
= 391 13650
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 13648 13655
imp 13656 89
imp 2467 607
all 13658
= 405 13582
imp 13660 89
all 13661
imp 13662 89
+ 13587 6
= 391 13664
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 13663 13669
imp 13670 89
imp 13659 13671
imp 13659 89
imp 13673 13595
imp 13674 89
imp 13672 13675
imp 13676 89
imp 13657 13677
imp 10497 13678
* 406 391
s 13680
= 405 13681
imp 13682 89
all 13683
imp 13684 89
* 1 13681
+ 13686 6
= 506 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13685 13692
imp 13693 89
imp 3978 13694
= 7 13681
imp 13696 89
all 13697
imp 13698 89
+ 13686 5
= 506 13700
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 13699 13705
imp 13706 89
imp 3980 13707
imp 13708 89
imp 13695 13709
imp 13710 89
imp 998 13711
imp 7209 13712
all 13713
spec 13714 5 2506
spec 13679 1 13715
mp 1830 13716 2506
all 13615
imp 7317 1031
all 13719
all 13720
= 444 4013
imp 13722 89
all 13723
imp 13724 89
imp 363 13657
imp 13725 13726
imp 13721 13727
s 2725
= 184 13729
imp 13730 89
all 13731
imp 13732 89
* 183 555
s 13734
= 7 13735
imp 13736 89
all 13737
imp 13738 89
* 1 13735
+ 13740 5
= 1671 13741
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 13739 13746
imp 13747 89
imp 13748 998
imp 13733 13749
all 13750
all 13751
imp 13323 998
imp 7133 13753
imp 13752 13754
all 13755
* 183 1671
s 13757
= 7 13758
imp 13759 89
all 13760
imp 13761 89
* 1 13758
+ 13763 5
= 1831 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13762 13769
imp 13770 89
imp 13771 1030
imp 888 13772
all 13773
all 13774
imp 903 1030
imp 1038 13776
imp 13775 13777
all 13778
all 13779
* 183 1831
s 13781
= 7 13782
imp 13783 89
all 13784
imp 13785 89
* 1 13782
+ 13787 5
= 2725 13788
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 13786 13793
imp 13794 89
= 1671 896
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 894 13800
imp 13801 89
imp 13795 13802
imp 888 13803
all 13804
all 13805
= 506 944
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 942 13811
imp 13812 89
imp 13813 13748
imp 1038 13814
imp 13806 13815
all 13816
all 13817
all 13818
* 183 2725
s 13820
= 7 13821
imp 13822 89
all 13823
imp 13824 89
* 1 13821
+ 13826 5
= 2836 13827
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 13825 13832
imp 13833 89
imp 13834 903
imp 888 13835
all 13836
all 13837
imp 1045 13771
imp 1038 13839
imp 13838 13840
all 13841
all 13842
all 13843
all 13844
= 5701 1023
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 1021 13850
imp 13851 89
imp 13852 903
imp 888 13853
all 13854
all 13855
= 2725 896
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 894 13861
imp 13862 89
imp 1045 13863
imp 1038 13864
imp 13856 13865
all 13866
all 13867
all 13868
all 13869
all 13870
spec 1054 255 2506
spec 13871 142 13872
spec 13845 127 13873
spec 13819 17 13874
spec 13780 1115 13875
spec 13756 5 13876
spec 13728 1 13877
mp 13718 13878 2506
mp 1938 13879 2506
mp 322 13880 2506
mp 13323 13717 13881
mp 13627 2506 2506
intro 13883
intro 13884
mp 13642 13882 13885
intro 13886
dne 13887
mp 1881 13888 2506
mp 13572 13626 13889
intro 13890
mp 1882 2506 13891
spec 13612 1 13616
mp 13576 13893 13625
mp 13640 2506 2506
intro 13895
intro 13896
mp 13642 13882 13897
intro 13898
dne 13899
mp 1883 13900 2506
mp 13639 13894 13901
intro 13902
mp 1884 13892 13903
intro 13904
intro 13905
= 25 506
imp 13907 89
all 13908
imp 13909 89
imp 1455 6922
imp 136 13911
spec 225 5 2506
spec 13912 391 13913
= 444 6
imp 13915 89
all 13916
imp 13917 89
imp 13918 136
spec 715 5 2506
spec 13919 391 13920
mp 1938 13921 2506
mp 13910 13914 13922
mp 13557 13923 2506
mp 1830 13906 13924
mp 1887 2506 13925
intro 13926
imp 2467 1177
all 13928
* 404 142
s 13930
= 6777 13931
imp 13932 89
all 13933
imp 13934 89
* 1 13931
+ 13936 183
= 255 13937
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
imp 13935 13942
imp 13943 89
imp 13929 13944
imp 13929 89
= 184 13931
imp 13947 89
all 13948
imp 13949 89
+ 13936 17
= 255 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13950 13956
imp 13957 89
imp 13946 13958
imp 13959 89
imp 13945 13960
imp 13961 89
subst 1242 5 391 2506 4128
imp 1879 400
imp 2467 13964
all 13965
* 7321 142
s 13967
= 405 13968
imp 13969 89
all 13970
imp 13971 89
* 1 13968
+ 13973 6
= 255 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 13972 13979
imp 13980 89
imp 13966 13981
imp 13966 89
= 7 13968
imp 13984 89
all 13985
imp 13986 89
+ 13973 5
= 255 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13987 13993
imp 13994 89
imp 13983 13995
imp 13996 89
imp 13982 13997
imp 13998 89
* 1934 127
s 14000
= 7 14001
imp 14002 89
all 14003
imp 14004 89
* 1 14001
+ 14006 5
= 142 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14005 14012
imp 14013 89
= 10776 14001
imp 14015 89
all 14016
imp 14017 89
+ 14006 391
= 142 14019
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 14018 14024
imp 14025 89
+ 1934 1
* 4013 142
s 14028
= 14027 14029
imp 14030 89
all 14031
imp 14032 89
* 1 14029
+ 14034 506
= 255 14035
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 14033 14040
imp 14041 89
= 7 14029
imp 14043 89
all 14044
imp 14045 89
+ 14034 5
= 255 14047
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 14046 14052
imp 14053 89
imp 14054 10807
imp 14042 14055
* 7129 255
s 14057
= 184 14058
imp 14059 89
all 14060
imp 14061 89
* 1 14058
+ 14063 17
= 500 14064
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
imp 14062 14069
imp 14070 89
= 7 14058
imp 14072 89
all 14073
imp 14074 89
+ 14063 5
= 500 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14075 14081
imp 14082 89
imp 14083 119
imp 14071 14084
all 14085
= 184 13644
imp 14087 89
all 14088
imp 14089 89
+ 13649 17
= 391 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 14090 14096
imp 14097 89
imp 13657 119
imp 14098 14099
all 14100
all 14101
= 506 344
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
imp 342 14107
imp 14108 89
= 506 356
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 355 14114
imp 14115 89
imp 14116 119
imp 14109 14117
all 14118
all 14119
all 14120
spec 369 127 2506
spec 14121 17 14122
spec 14102 391 14123
spec 14086 500 14124
spec 14056 1 14125
* 1934 255
s 14127
= 10776 14128
imp 14129 89
all 14130
imp 14131 89
* 1 14128
+ 14133 391
= 500 14134
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 14132 14139
imp 14140 89
= 14027 1934
imp 14142 89
all 14143
imp 14144 89
+ 4013 1
= 14146 4013
imp 14147 89
all 14148
imp 14149 89
* 4013 500
s 14151
= 7 14152
imp 14153 89
all 14154
imp 14155 89
* 1 14152
+ 14157 5
= 391 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14156 14163
imp 14164 89
imp 14165 14054
imp 14150 14166
spec 13615 391 2506
spec 14167 500 14168
spec 107 1115 2506
mp 14145 14169 14170
mp 14141 14171 2506
mp 14026 14126 14172
= 184 821
imp 14174 89
all 14175
imp 14176 89
* 1 821
+ 14178 17
= 255 14179
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 14177 14184
imp 14185 89
subst 14186 5 391 2506 2506
mp 14014 14173 14187
subst 13999 500 1 14188 2506
subst 13962 391 5 13963 14189
mp 1887 2506 14190
intro 14191
mp 13557 13927 14192
intro 14193
dne 14194
intro 14195
intro 14196
gen 14197
gen 14198
mp 1972 2506 14199
mp 13298 14200 2506
intro 14201
mp 13301 13555 14202
intro 14203
mp 13304 13496 14204
intro 14205
mp 13494 13495 14206
intro 14207
intro 14208
mp 13425 2506 12902
mp 7505 2506 2506
intro 14211
dne 14212
intro 14213
mp 13438 14210 14214
intro 14215
mp 13441 14209 14216
intro 14217
mp 13327 2506 2506
intro 14219
intro 14220
mp 13329 2506 14221
intro 14222
dne 14223
mp 13327 14218 14224
intro 14225
mp 13298 2506 2506
intro 14227
intro 14228
mp 13329 2506 14229
intro 14230
dne 14231
mp 13298 14226 14232
intro 14233
mp 13330 14234 2506
mp 13424 2506 14235
intro 14236
gen 14237
mp 13332 2506 14238
intro 14239
dne 14240
mp 13399 2506 14241
intro 14242
gen 14243
mp 13335 13374 14244
intro 14245
dne 14246
intro 14247
mp 979 2506 2506
intro 14249
intro 14250
mp 1060 2506 14251
intro 14252
dne 14253
mp 979 14248 14254
intro 14255
mp 1058 2506 2506
intro 14257
intro 14258
mp 1060 2506 14259
intro 14260
dne 14261
mp 1058 14256 14262
intro 14263
mp 1061 2506 2506
intro 14265
intro 14266
mp 1063 2506 14267
intro 14268
dne 14269
mp 1061 14264 14270
intro 14271
mp 386 2506 2506
intro 14273
intro 14274
mp 1063 2506 14275
intro 14276
dne 14277
mp 386 14272 14278
intro 14279
mp 1064 14280 2506
mp 13310 2506 14281
intro 14282
gen 14283
mp 1066 2506 14284
intro 14285
dne 14286
mp 13014 2506 14287
intro 14288
gen 14289
mp 1069 2506 14290
intro 14291
dne 14292
intro 14293
intro 14294
gen 14295
gen 14296
gen 14297
mp 1109 13285 14298
intro 14299
imp 13437 89
imp 1972 14301
imp 14302 89
imp 14303 89
imp 386 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 13437 13328
imp 14313 89
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
all 14318
spec 13348 17 13373
= 8035 4023
imp 14321 89
all 14322
imp 14323 89
+ 4028 500
= 17 14325
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 14324 14330
imp 14331 89
imp 14332 89
imp 5155 14333
imp 14334 89
imp 14335 89
imp 386 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
= 10776 7139
imp 14345 89
all 14346
imp 14347 89
+ 7144 391
= 17 14349
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 14348 14354
imp 14355 89
imp 14356 89
imp 7136 14357
imp 14358 89
imp 14359 89
imp 386 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
= 127 14325
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 14324 14373
imp 14374 89
imp 14375 89
imp 13478 14376
imp 14377 89
imp 14378 89
imp 13448 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
spec 14366 5 2506
spec 14382 1 2506
mp 13437 14200 2506
intro 14387
mp 14303 13555 14388
intro 14389
mp 14306 14386 14390
intro 14391
mp 14384 14385 14392
intro 14393
intro 14394
mp 13425 2506 14214
mp 13438 14396 12902
intro 14397
mp 13441 14395 14398
intro 14399
mp 14313 2506 14221
intro 14401
dne 14402
mp 13327 14400 14403
intro 14404
mp 13437 2506 2506
intro 14406
intro 14407
mp 14313 2506 14408
intro 14409
dne 14410
mp 13437 14405 14411
intro 14412
mp 14314 14413 2506
mp 14368 2506 14414
intro 14415
gen 14416
mp 14316 2506 14417
intro 14418
dne 14419
mp 14344 2506 14420
intro 14421
gen 14422
mp 14319 14320 14423
intro 14424
dne 14425
intro 14426
mp 979 14427 14254
intro 14428
mp 1058 14429 14262
intro 14430
mp 1061 14431 14270
intro 14432
mp 386 14433 14278
intro 14434
mp 1064 14435 2506
mp 14312 2506 14436
intro 14437
gen 14438
mp 1066 2506 14439
intro 14440
dne 14441
mp 13138 2506 14442
intro 14443
gen 14444
mp 1069 2506 14445
intro 14446
dne 14447
intro 14448
intro 14449
gen 14450
gen 14451
gen 14452
mp 1078 14300 14453
intro 14454
* 276 391
s 14456
= 7 14457
imp 14458 89
all 14459
imp 14460 89
* 1 14457
+ 14462 5
= 506 14463
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
imp 14461 14468
imp 14469 89
imp 14470 89
all 14471
imp 1030 89
all 14473
imp 14474 89
= 1671 315
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
imp 313 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
all 14485
spec 498 500 2506
spec 14486 255 14487
spec 14475 5 14488
= 184 14457
imp 14490 89
all 14491
imp 14492 89
+ 14462 17
= 506 14494
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 14493 14499
imp 14500 89
* 253 506
s 14502
= 7 14503
imp 14504 89
all 14505
imp 14506 89
* 1 14503
+ 14508 5
= 555 14509
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 14507 14514
imp 14515 89
= 184 784
imp 14517 89
all 14518
imp 14519 89
* 1 784
+ 14521 17
= 500 14522
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14520 14527
imp 14528 89
= 7 784
imp 14530 89
all 14531
imp 14532 89
+ 14521 5
= 500 14534
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
imp 14533 14539
imp 14540 89
* 253 500
s 14542
= 184 14543
imp 14544 89
all 14545
imp 14546 89
* 1 14543
+ 14548 17
= 391 14549
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
imp 14547 14554
imp 14555 89
= 7 14543
imp 14557 89
all 14558
imp 14559 89
+ 14548 5
= 391 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 14560 14566
imp 14567 89
imp 14568 119
imp 14556 14569
s 3018
= 184 14571
imp 14572 89
all 14573
imp 14574 89
* 1 14571
+ 14576 17
= 506 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 14575 14582
imp 14583 89
= 7 14571
imp 14585 89
all 14586
imp 14587 89
+ 14576 5
= 506 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 14588 14594
imp 14595 89
imp 14596 119
imp 14584 14597
all 14598
* 276 506
s 14600
= 184 14601
imp 14602 89
all 14603
imp 14604 89
* 1 14601
+ 14606 17
= 555 14607
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 14605 14612
imp 14613 89
= 7 14601
imp 14615 89
all 14616
imp 14617 89
+ 14606 5
= 555 14619
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 14618 14624
imp 14625 89
imp 14626 119
imp 14614 14627
all 14628
all 14629
= 1671 344
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 342 14635
imp 14636 89
= 1671 356
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 355 14642
imp 14643 89
imp 14644 119
imp 14637 14645
all 14646
all 14647
all 14648
spec 369 255 2506
spec 14649 142 14650
spec 14630 17 14651
spec 14599 1 14652
spec 14570 5 14653
= 444 142
imp 14655 89
all 14656
imp 14657 89
= 254 255
imp 14659 89
all 14660
imp 14661 89
imp 14516 14568
imp 14662 14663
imp 983 13749
all 14665
spec 14666 17 2506
spec 14664 1 14667
mp 14658 14668 2506
mp 14470 14669 2506
mp 14541 14654 14670
mp 14529 14671 2506
subst 14516 1 5 14672 2506
mp 14501 2506 14673
intro 14674
gen 14675
mp 14472 14489 14676
intro 14677
dne 14678
intro 14679
intro 14680
intro 14681
gen 14682
gen 14683
gen 14684
gen 14685
gen 14686
gen 14687
gen 14688
mp 1055 14455 14689
intro 14690
imp 772 731
imp 692 14692
all 14693
+ 255 17
+ 14695 1
= 14696 5
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 14694 14701
imp 14702 89
imp 14703 89
imp 692 14704
imp 14705 89
imp 14706 89
all 14707
+ 3411 1
= 14709 5
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 734 14714
imp 14715 89
imp 14716 89
imp 692 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
spec 744 128 2506
spec 14722 5 14723
imp 1030 322
imp 554 14725
all 14726
all 14727
imp 14728 89
imp 637 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 998 951
imp 983 14738
all 14739
all 14740
imp 14741 89
all 14742
= 8 255
imp 14744 89
all 14745
imp 14746 89
imp 14747 731
imp 692 14748
all 14749
imp 1030 951
imp 554 14751
all 14752
all 14753
imp 14754 89
all 14755
imp 14756 89
imp 6798 14757
imp 14750 14758
imp 692 14759
= 12067 5
imp 14761 89
all 14762
imp 14763 89
imp 13748 951
imp 888 14765
all 14766
all 14767
imp 14768 89
all 14769
imp 14770 89
imp 14764 14771
imp 734 14772
imp 692 14773
all 14774
= 12122 5
imp 14776 89
all 14777
imp 14778 89
= 1831 896
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 894 14784
imp 14785 89
imp 14786 951
imp 888 14787
all 14788
all 14789
imp 14790 89
all 14791
imp 14792 89
imp 14779 14793
imp 734 14794
imp 692 14795
all 14796
all 14797
spec 964 142 2506
spec 14798 127 14799
spec 14775 17 14800
spec 14760 1 14801
mp 692 14802 2506
mp 14694 14803 2506
= 4174 14695
imp 14805 89
all 14806
imp 14807 89
= 4186 3411
imp 14809 89
all 14810
imp 14811 89
imp 14713 6798
imp 14812 14813
= 12067 17
imp 14815 89
all 14816
imp 14817 89
imp 123 14764
imp 14818 14819
all 14820
spec 140 142 2506
spec 14821 4247 14822
spec 14814 1 14823
= 4247 4247
spec 14806 5 2506
refl 4247
law 14827
mp 14825 14826 14828
intro 14829
mp 14808 14824 14830
mp 14700 14831 2506
mp 6976 14804 14832
= 7181 1850
imp 14834 89
all 14835
imp 14836 89
+ 1855 255
= 17 14838
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
imp 14837 14843
imp 14844 89
imp 13748 322
imp 1830 14846
all 14847
all 14848
imp 14849 89
imp 14845 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
* 256 127
s 14859
= 254 14860
imp 14861 89
all 14862
imp 14863 89
* 1 14860
+ 14865 142
= 5 14866
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
imp 14864 14871
imp 14872 89
= 142 13316
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
imp 13314 14878
imp 14879 89
= 127 13316
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 13314 14885
imp 14886 89
imp 14880 14887
imp 554 14888
all 14889
all 14890
imp 14891 89
imp 14873 14892
imp 14893 89
imp 14894 89
all 14895
imp 14747 399
imp 692 14897
all 14898
imp 10682 606
imp 692 14900
all 14901
* 501 142
s 14903
= 184 14904
imp 14905 89
all 14906
imp 14907 89
* 1 14904
+ 14909 17
= 5 14910
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 14908 14915
imp 14916 89
= 255 896
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 894 14922
imp 14923 89
imp 14924 910
imp 1830 14925
all 14926
all 14927
imp 14928 89
imp 14917 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 727 14934
imp 14902 14935
imp 874 14936
imp 727 602
imp 692 14938
all 14939
= 5 14522
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14520 14945
imp 14946 89
= 500 991
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
imp 989 14952
imp 14953 89
= 127 991
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 989 14959
imp 14960 89
imp 14954 14961
imp 888 14962
all 14963
all 14964
imp 14965 89
imp 14947 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 772 14971
imp 14940 14972
imp 768 14973
all 14974
spec 926 1 2506
spec 925 5 14976
spec 14975 127 14977
spec 14937 17 14978
mp 688 14979 2506
mp 14899 14980 2506
= 14709 17
imp 14982 89
all 14983
imp 14984 89
= 128 3411
imp 14986 89
all 14987
imp 14988 89
= 143 3414
imp 14990 89
all 14991
imp 14992 89
+ 3414 1
= 14994 5
imp 14995 89
all 14996
imp 14997 89
imp 14998 936
imp 14993 14999
spec 6979 14695 6980
spec 15000 5 15001
+ 17 255
= 15003 14695
spec 14987 255 2506
spec 3203 255 3204
mp 15004 15005 15006
intro 15007
mp 14989 15002 15008
mp 14985 15009 2506
mp 132 14981 15010
= 8035 2667
imp 15012 89
all 15013
imp 15014 89
+ 2672 500
= 17 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15015 15021
imp 15022 89
imp 13771 322
imp 2662 15024
all 15025
all 15026
imp 15027 89
imp 15023 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
spec 15034 1 2506
imp 1030 14887
imp 554 15038
all 15039
all 15040
imp 15041 89
imp 14873 15042
imp 15043 89
spec 14853 17 2506
mp 14873 2506 2506
= 255 13650
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 13648 15051
imp 15052 89
= 142 13650
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 13648 15058
imp 15059 89
imp 15053 15060
imp 10472 15061
= 255 991
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
imp 989 15067
imp 15068 89
imp 14954 15069
imp 2662 15070
all 15071
spec 15072 5 2506
spec 15062 1 15073
mp 554 15074 2506
* 276 555
s 15076
= 7 15077
imp 15078 89
all 15079
imp 15080 89
* 1 15077
+ 15082 5
= 1671 15083
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 15081 15088
imp 15089 89
imp 15090 15053
imp 10472 15091
imp 13771 14954
imp 2662 15093
all 15094
spec 15095 5 2506
spec 15092 1 15096
mp 554 15097 2506
mp 1030 15098 2506
mp 14880 15075 15099
intro 15100
intro 15101
gen 15102
gen 15103
mp 15041 15046 15104
intro 15105
mp 15044 15045 15106
intro 15107
mp 14855 15037 15108
intro 15109
intro 15110
mp 14891 2506 2506
intro 15112
intro 15113
mp 14893 2506 15114
intro 15115
dne 15116
mp 14891 15111 15117
intro 15118
intro 15046
intro 15120
mp 14893 2506 15121
intro 15122
dne 15123
mp 14873 15119 15124
intro 15125
mp 14894 15126 2506
mp 15036 2506 15127
intro 15128
gen 15129
mp 14896 15011 15130
intro 15131
dne 15132
mp 14858 2506 15133
intro 15134
gen 15135
mp 14743 14833 15136
intro 15137
dne 15138
intro 15139
mp 14700 2506 2506
intro 15141
intro 15142
mp 14702 2506 15143
intro 15144
dne 15145
mp 14700 15140 15146
intro 15147
mp 14694 2506 2506
intro 15149
intro 15150
mp 14702 2506 15151
intro 15152
dne 15153
mp 14694 15148 15154
intro 15155
mp 14703 2506 2506
intro 15157
intro 15158
mp 14705 2506 15159
intro 15160
dne 15161
mp 14703 15156 15162
intro 15163
mp 692 2506 2506
intro 15165
intro 15166
mp 14705 2506 15167
intro 15168
dne 15169
mp 692 15164 15170
intro 15171
mp 14706 15172 2506
mp 14737 2506 15173
intro 15174
gen 15175
mp 14708 14724 15176
intro 15177
dne 15178
gen 15179
gen 15180
gen 15181
gen 15182
mp 1015 14691 15183
intro 15184
imp 998 14887
imp 1497 15186
all 15187
all 15188
imp 15189 89
all 15190
imp 15191 89
imp 727 15192
all 15193
spec 15193 5 2506
mp 9658 15195 9684
intro 15196
= 184 253
imp 15198 89
all 15199
imp 15200 89
imp 15201 15186
all 15202
all 15203
imp 15204 89
all 15205
imp 15206 89
imp 819 15207
imp 15193 15208
all 15209
= 2 17
imp 15211 89
all 15212
imp 15213 89
imp 390 952
all 15215
all 15216
imp 15217 89
all 15218
imp 15219 89
imp 15214 15220
ind 15193
= 0 315
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 313 15227
imp 15228 89
imp 13323 15229
imp 390 15230
all 15231
all 15232
spec 15218 0 2506
= 184 17
imp 15235 89
all 15236
imp 15237 89
spec 196 5 2506
= 444 0
imp 15240 89
all 15241
imp 15242 89
imp 112 6922
imp 15243 15244
= 254 17
imp 15246 89
all 15247
imp 15248 89
imp 123 10635
imp 15249 15250
all 15251
spec 140 6 2506
spec 15252 0 15253
spec 15245 5 15254
mp 390 15255 2506
spec 112 5 2506
mp 15214 15256 15257
mp 15238 15239 15258
intro 15259
dne 15260
intro 15261
intro 15262
gen 15263
gen 15264
mp 15233 15234 15265
intro 15266
intro 15267
mp 15221 15222 15268
mp 727 2506 2506
= 184 256
imp 15271 89
all 15272
imp 15273 89
imp 1030 910
imp 15274 15275
all 15276
all 15277
imp 15278 89
all 15279
imp 15280 89
imp 13657 89
all 15282
imp 998 89
all 15284
imp 15285 89
= 555 315
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 313 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
all 15296
spec 498 255 2506
spec 15297 142 15298
spec 15286 5 15299
imp 13748 14961
imp 505 15301
all 15302
all 15303
imp 15304 89
all 15305
imp 15306 89
= 184 3162
imp 15308 89
all 15309
imp 15310 89
* 1 3162
+ 15312 17
= 5 15313
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 15311 15318
imp 15319 89
imp 15069 14961
imp 983 15321
all 15322
all 15323
imp 15324 89
imp 15320 15325
imp 15326 89
imp 15327 89
all 15328
imp 14747 659
imp 692 15330
all 15331
* 256 500
s 15333
= 184 15334
imp 15335 89
all 15336
imp 15337 89
* 1 15334
+ 15339 17
= 5 15340
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
imp 15338 15345
imp 15346 89
= 500 1023
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 1021 15352
imp 15353 89
= 127 1023
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
imp 1021 15359
imp 15360 89
imp 15354 15361
imp 554 15362
all 15363
all 15364
imp 15365 89
imp 15347 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 14747 15371
imp 15332 15372
imp 9834 15373
imp 727 395
imp 692 15375
all 15376
= 5 14494
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
imp 14493 15382
imp 15383 89
= 391 13741
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
imp 13739 15389
imp 15390 89
= 127 13741
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 13739 15396
imp 15397 89
imp 15391 15398
imp 888 15399
all 15400
all 15401
imp 15402 89
imp 15384 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 10682 15408
imp 15377 15409
imp 9863 15410
all 15411
= 506 896
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 894 15417
imp 15418 89
imp 15419 910
imp 888 15420
all 15421
all 15422
imp 15423 89
imp 884 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 727 15429
imp 877 15430
imp 874 15431
all 15432
all 15433
spec 926 5 2506
spec 15434 127 15435
spec 15412 17 15436
spec 15374 1 15437
mp 768 15438 2506
= 8 391
imp 15440 89
all 15441
imp 15442 89
imp 15443 659
imp 692 15444
spec 15445 1 2506
mp 692 15446 2506
= 143 500
imp 15448 89
all 15449
imp 15450 89
imp 6976 123
imp 9764 15452
spec 140 1 2506
spec 139 127 15454
spec 15453 255 15455
mp 772 15456 2506
mp 15451 15457 2506
mp 10682 15447 15458
intro 15459
intro 15460
gen 15461
mp 775 15439 15462
= 12067 142
imp 15464 89
all 15465
imp 15466 89
imp 14779 123
imp 13910 15468
spec 139 500 15454
spec 15469 127 15470
* 253 391
s 15472
= 7 15473
imp 15474 89
all 15475
imp 15476 89
* 1 15473
+ 15478 5
= 506 15479
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
imp 15477 15484
imp 15485 89
= 8 506
imp 15487 89
all 15488
imp 15489 89
imp 15486 15490
= 8 555
imp 15492 89
all 15493
imp 15494 89
imp 1030 15495
all 15496
= 8 1671
imp 15498 89
all 15499
imp 15500 89
imp 14482 15501
all 15502
all 15503
spec 931 500 2506
spec 15504 255 15505
spec 15497 17 15506
spec 15491 1 15507
mp 13657 15508 2506
mp 15443 15471 15509
mp 15467 15510 2506
mp 772 15463 15511
imp 13771 15361
imp 1119 15513
all 15514
all 15515
imp 15516 89
all 15517
imp 15518 89
spec 15517 1 2506
= 5 255
imp 15521 89
= 444 391
imp 15523 89
all 15524
imp 15525 89
= 500 14619
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 14618 15531
imp 15532 89
= 142 14619
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 14618 15538
imp 15539 89
imp 15533 15540
imp 15526 15541
= 255 13741
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
imp 13739 15547
imp 15548 89
imp 15391 15549
imp 1830 15550
all 15551
spec 15552 5 2506
spec 15542 1 15553
mp 983 15554 2506
* 276 1671
s 15556
= 7 15557
imp 15558 89
all 15559
imp 15560 89
* 1 15557
+ 15562 5
= 1831 15563
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
imp 15561 15568
imp 15569 89
imp 15570 15533
imp 15526 15571
imp 13795 15391
imp 1830 15573
all 15574
spec 15575 5 2506
spec 15572 1 15576
mp 983 15577 2506
mp 13748 15578 2506
mp 15069 15555 15579
intro 15580
spec 13912 255 13913
spec 13919 255 13920
mp 505 15583 2506
mp 9769 15582 15584
mp 15522 15585 2506
mp 983 15581 15586
mp 14961 2506 15587
intro 15588
* 6 506
s 15590
= 184 15591
imp 15592 89
all 15593
imp 15594 89
* 1 15591
+ 15596 17
= 142 15597
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
imp 15595 15602
imp 15603 89
subst 1242 5 255 2506 4128
* 501 555
s 15606
= 7 15607
imp 15608 89
all 15609
imp 15610 89
* 1 15607
+ 15612 5
= 1671 15613
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
imp 15611 15618
imp 15619 89
* 1115 506
s 15621
= 7 15622
imp 15623 89
all 15624
imp 15625 89
* 1 15622
+ 15627 5
= 142 15628
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 15626 15633
imp 15634 89
= 254 15607
imp 15636 89
all 15637
imp 15638 89
+ 15612 142
= 1671 15640
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 15639 15645
imp 15646 89
* 1115 1671
s 15648
= 7181 15649
imp 15650 89
all 15651
imp 15652 89
* 1 15649
+ 15654 255
= 1831 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 15653 15660
imp 15661 89
= 7 15649
imp 15663 89
all 15664
imp 15665 89
+ 15654 5
= 1831 15667
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 15666 15672
imp 15673 89
imp 15674 12430
imp 15662 15675
* 1934 1831
s 15677
= 184 15678
imp 15679 89
all 15680
imp 15681 89
* 1 15678
+ 15683 17
= 2725 15684
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
imp 15682 15689
imp 15690 89
= 7 15678
imp 15692 89
all 15693
imp 15694 89
+ 15683 5
= 2725 15696
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
imp 15695 15701
imp 15702 89
imp 15703 119
imp 15691 15704
all 15705
* 276 2725
s 15707
= 184 15708
imp 15709 89
all 15710
imp 15711 89
* 1 15708
+ 15713 17
= 2836 15714
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
imp 15712 15719
imp 15720 89
= 7 15708
imp 15722 89
all 15723
imp 15724 89
+ 15713 5
= 2836 15726
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 15725 15731
imp 15732 89
imp 15733 119
imp 15721 15734
all 15735
all 15736
= 5701 344
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 342 15742
imp 15743 89
= 5701 356
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 355 15749
imp 15750 89
imp 15751 119
imp 15744 15752
all 15753
all 15754
all 15755
spec 369 555 2506
spec 15756 506 15757
spec 15737 255 15758
spec 15706 127 15759
spec 15676 1 15760
mp 15647 15761 2506
mp 15620 15762 2506
subst 15635 127 1 15763 2506
intro 15764
* 6 1671
s 15766
= 184 15767
imp 15768 89
all 15769
imp 15770 89
* 1 15767
+ 15772 17
= 1831 15773
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 15771 15778
imp 15779 89
refl 255
law 15781
subst 5679 255 5 15605 15782
subst 15780 5 255 15783 2506
mp 15620 15765 15784
subst 15604 255 5 15605 15785
mp 14961 2506 15786
intro 15787
mp 15522 15589 15788
intro 15789
dne 15790
intro 15791
intro 15792
gen 15793
gen 15794
mp 15304 15520 15795
intro 15796
intro 15797
mp 15324 2506 2506
intro 15799
intro 15800
mp 15326 2506 15801
intro 15802
dne 15803
mp 15324 15798 15804
intro 15805
mp 15320 2506 2506
intro 15807
intro 15808
mp 15326 2506 15809
intro 15810
dne 15811
mp 15320 15806 15812
intro 15813
mp 15327 15814 2506
mp 15519 2506 15815
intro 15816
gen 15817
mp 15329 15512 15818
intro 15819
dne 15820
mp 15307 2506 15821
intro 15822
gen 15823
mp 15283 15300 15824
intro 15825
dne 15826
mp 15281 2506 15827
intro 15828
gen 15829
mp 15191 15270 15830
intro 15831
dne 15832
intro 15833
= 25 183
imp 15835 89
all 15836
imp 15837 89
imp 201 123
imp 15838 15839
spec 139 208 15454
spec 15840 17 15841
mp 117 15842 6931
mp 819 15843 2506
mp 727 15834 15844
intro 15845
intro 15846
gen 15847
mp 15210 15269 15848
mp 15194 15197 15849
intro 15850
intro 15851
intro 15852
gen 15853
gen 15854
gen 15855
gen 15856
mp 965 15185 15857
intro 15858
mp 319 2506 2506
intro 15860
intro 15861
mp 321 2506 15862
intro 15863
dne 15864
+ 5 314
= 15866 142
spec 9762 314 2506
* 5 338
+ 17 15869
= 15870 1
subst 2819 142 315 2506 10810
spec 3308 314 3309
subst 15871 315 142 15872 15873
mp 15867 15868 15874
intro 15875
mp 9764 2506 15876
intro 15877
gen 15878
mp 318 15865 15879
intro 15880
dne 15881
intro 15882
gen 15883
gen 15884
gen 15885
gen 15886
mp 932 15859 15887
intro 15888
s 10756
* 15890 1
* 3162 17
s 15892
= 15891 15893
imp 15894 89
all 15895
imp 15896 89
imp 1406 15897
all 15898
imp 15899 89
all 15900
imp 219 602
imp 692 15902
all 15903
* 6 500
s 15905
* 15906 1
* 13644 17
s 15908
= 15907 15909
imp 15910 89
all 15911
imp 15912 89
imp 819 15913
all 15914
imp 15915 89
all 15916
imp 15917 89
imp 15904 15918
imp 768 15919
spec 836 17 2506
spec 15920 5 15921
mp 874 15922 2506
mp 877 15923 2506
= 444 3162
imp 15925 89
all 15926
imp 15927 89
+ 15312 127
= 5 15929
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 15928 15934
imp 15935 89
imp 998 14961
imp 983 15937
all 15938
all 15939
imp 15940 89
imp 15936 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
* 338 5
s 15947
* 337 255
+ 15949 17
* 15948 15950
+ 255 15951
= 15952 344
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 342 15957
imp 15958 89
* 15334 127
s 15960
* 15333 391
+ 15962 142
* 15961 15963
+ 391 15964
= 15965 896
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 894 15970
imp 15971 89
imp 903 15972
imp 888 15973
all 15974
all 15975
imp 15976 89
imp 15959 15977
imp 15978 89
s 323
* 308 142
+ 15981 5
* 15980 15982
+ 142 15983
spec 15944 15984 2506
= 25 337
imp 15986 89
all 15987
imp 15988 89
imp 136 13918
spec 190 5 2506
spec 15990 308 15991
= 143 337
imp 15993 89
all 15994
imp 15995 89
imp 6976 136
imp 10674 15997
= 143 17
imp 15999 89
all 16000
imp 16001 89
imp 123 936
imp 16002 16003
all 16004
spec 140 5 2506
spec 16005 127 16006
spec 15998 308 16007
mp 9678 16008 2506
+ 13519 1
= 16010 337
imp 16011 89
all 16012
imp 16013 89
= 143 13519
imp 16015 89
all 16016
imp 16017 89
* 51 255
= 4174 16019
imp 16020 89
all 16021
imp 16022 89
+ 16019 1
= 16024 5
imp 16025 89
all 16026
imp 16027 89
imp 16028 6976
imp 16023 16029
= 4186 17
imp 16031 89
all 16032
imp 16033 89
imp 123 6798
imp 16034 16035
all 16036
spec 140 127 2506
spec 16037 3208 16038
spec 16030 308 16039
= 127 3208
spec 12431 3208 12432
= 1 13519
spec 56 127 2506
refl 3208
law 16045
subst 16043 3208 127 16044 16046
mp 16041 16042 16047
mp 16018 16040 16048
= 143 142
imp 16050 89
all 16051
imp 16052 89
= 16024 261
imp 16054 89
all 16055
imp 16056 89
imp 6976 16057
imp 10631 16058
= 371 256
imp 16060 89
all 16061
imp 16062 89
+ 3206 1
= 16064 572
imp 16065 89
all 16066
imp 16067 89
imp 123 16068
imp 16063 16069
all 16070
= 16064 163
imp 16072 89
all 16073
imp 16074 89
imp 123 16075
imp 874 16076
all 16077
all 16078
spec 172 51 2506
spec 16079 183 16080
spec 16071 127 16081
spec 16059 127 16082
spec 475 17 2506
mp 10627 16083 16084
spec 107 127 2506
mp 16053 16085 16086
mp 16014 16049 16087
mp 15996 16009 16088
mp 15989 15992 16089
mp 342 2506 16090
* 1 15982
+ 16092 142
* 16093 309
+ 16094 5
= 15984 16095
spec 15954 16093 2506
s 851
* 16098 15950
+ 255 16099
* 1 15950
+ 16101 255
* 16102 338
+ 16103 17
= 16100 16104
* 3162 1
s 16106
* 3161 500
+ 16108 5
* 16107 16109
+ 500 16110
* 1 16109
+ 16112 500
* 16113 3162
+ 16114 5
= 16111 16115
all 16116
* 15334 1
s 16118
* 15333 17
+ 16120 5
* 16119 16121
+ 17 16122
* 1 16121
+ 16124 17
* 16125 15334
+ 16126 5
= 16123 16127
all 16128
all 16129
spec 849 308 2506
spec 16130 142 16131
spec 16117 5 16132
spec 16105 1 16133
mp 16096 16097 16134
intro 16135
mp 15956 16091 16136
intro 16137
mp 15959 2506 16138
* 890 1
= 16140 15964
imp 16141 89
all 16142
imp 16143 89
* 14457 1
= 16145 5
imp 16146 89
all 16147
imp 16148 89
+ 506 5
= 16150 14494
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 14493 16155
imp 16156 89
imp 16149 16157
imp 14501 16158
+ 16108 127
* 15893 16160
= 184 14503
imp 16162 89
all 16163
imp 16164 89
+ 14508 17
= 555 16166
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 16165 16171
imp 16172 89
* 14503 1
= 16174 5
imp 16175 89
all 16176
imp 16177 89
+ 555 5
= 16179 16166
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 16165 16184
imp 16185 89
imp 16178 16186
imp 16173 16187
all 16188
= 184 15077
imp 16190 89
all 16191
imp 16192 89
+ 15082 17
= 1671 16194
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 16193 16199
imp 16200 89
* 15077 1
= 16202 5
imp 16203 89
all 16204
imp 16205 89
+ 1671 5
= 16207 16194
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 16193 16212
imp 16213 89
imp 16206 16214
imp 16201 16215
all 16216
all 16217
= 1831 344
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
imp 342 16223
imp 16224 89
+ 1831 5
= 16226 344
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
imp 342 16231
imp 16232 89
imp 855 16233
imp 16225 16234
all 16235
all 16236
all 16237
spec 869 500 2506
spec 16238 255 16239
spec 16218 5 16240
spec 16189 1 16241
spec 16159 16161 16242
mp 903 16243 2506
= 16140 15961
imp 16245 89
all 16246
imp 16247 89
* 501 391
s 16249
* 16250 142
s 16251
= 16145 16252
imp 16253 89
all 16254
imp 16255 89
* 16252 5
= 16145 16257
imp 16258 89
all 16259
imp 16260 89
imp 16256 16261
= 16174 17
imp 16263 89
all 16264
imp 16265 89
= 16174 69
imp 16267 89
all 16268
imp 16269 89
imp 16266 16270
all 16271
spec 712 15890 2506
spec 16272 15893 16273
spec 16262 16160 16274
* 6 391
s 16276
* 16277 1
= 16278 16252
imp 16279 89
all 16280
imp 16281 89
imp 5571 16282
spec 16283 5 2506
mp 888 16284 2506
mp 16248 16275 16285
mp 16144 16244 16286
intro 16287
intro 16288
gen 16289
gen 16290
mp 15976 16139 16291
intro 16292
mp 15979 15985 16293
intro 16294
mp 15946 2506 16295
intro 16296
gen 16297
mp 15901 15924 16298
intro 16299
dne 16300
intro 16301
intro 16302
intro 16303
gen 16304
gen 16305
gen 16306
gen 16307
mp 927 15889 16308
intro 16309
mp 342 2506 2506
intro 16311
intro 16312
mp 350 2506 16313
intro 16314
dne 16315
mp 342 2506 16316
mp 348 2506 2506
intro 16318
intro 16319
mp 350 2506 16320
intro 16321
dne 16322
+ 500 17
= 16324 15929
imp 16325 89
all 16326
imp 16327 89
= 16106 17
imp 16329 89
all 16330
+ 15339 142
= 3872 16332
imp 16333 89
all 16334
imp 16335 89
* 8 3162
+ 16337 127
= 16324 16338
spec 16334 8 2506
* 18 15334
+ 16341 142
= 3202 16342
* 5 3162
+ 16344 127
subst 8264 500 16345 2506 8278
* 17 15334
+ 16347 142
+ 16348 1
= 16349 16342
* 15334 5
= 1 16351
refl 16106
law 16353
subst 16352 16106 17 2506 16354
subst 1222 17 16106 16355 5066
+ 16348 16351
= 16357 1
* 1 9226
* 5 9226
* 5 255
+ 16361 127
+ 16360 16362
+ 5 16363
+ 9458 16364
+ 16359 16365
+ 1 16366
= 1 16342
= 16342 1
+ 16360 16361
+ 5 16370
+ 9458 16371
+ 16359 16372
+ 1 16373
+ 16374 127
* 5 7455
* 17 7455
+ 16377 11460
+ 17 16378
+ 11592 16379
+ 16376 16380
+ 5 16381
+ 16382 142
= 16383 1
+ 16373 127
+ 1 16385
+ 16381 142
+ 5 16387
= 16388 8
= 16387 1
+ 16372 127
+ 16359 16391
+ 16380 142
+ 16376 16393
+ 16376 1
= 16394 16395
= 16393 1
+ 16371 127
+ 9458 16398
+ 16379 142
+ 11592 16400
+ 11592 1
= 16401 16402
= 16400 1
+ 16370 127
+ 5 16405
+ 16378 142
+ 17 16407
= 16408 25
+ 16378 1
+ 11460 1
+ 16377 16411
= 16410 16412
* 500 391
* 127 16414
+ 16415 5
+ 16416 1
+ 16415 8
= 16417 16418
all 16419
spec 23 16360 2506
spec 16420 16361 16421
spec 16413 127 16422
refl 16406
law 16424
subst 16409 16405 16363 16423 16425
+ 16379 1
+ 17 16410
= 16427 16428
= 174 5218
all 16430
spec 23 5 2506
spec 16431 16370 16432
spec 16429 127 16433
subst 16404 16406 16364 16426 16434
refl 16399
law 16436
subst 16403 16398 16364 16435 16437
+ 16380 1
+ 11592 16427
= 16439 16440
+ 11594 5
+ 16442 1
+ 11594 8
= 16443 16444
all 16445
spec 23 9458 2506
spec 16446 16371 16447
spec 16441 127 16448
subst 16397 16399 16365 16438 16449
refl 16392
law 16451
subst 16396 16391 16365 16450 16452
+ 16381 1
+ 16376 16439
= 16454 16455
* 17 16414
+ 16457 5
+ 16458 1
+ 16457 8
= 16459 16460
all 16461
spec 23 16359 2506
spec 16462 16372 16463
spec 16456 127 16464
subst 16390 16392 16366 16453 16465
refl 16386
law 16467
subst 16389 16385 16366 16466 16468
+ 16382 1
+ 5 16454
= 16470 16471
spec 22 16373 4535
spec 16472 127 16473
subst 16384 16386 16367 16469 16474
= 16342 4491
= 16341 1
+ 9226 255
+ 51 16478
* 13 16479
+ 7455 500
+ 51 16481
* 2398 16482
= 16483 1
+ 16359 9458
+ 1 16485
+ 16486 16371
+ 16376 11592
+ 5 16488
+ 16489 16379
= 16490 1
+ 16485 16371
+ 1 16492
+ 16488 16379
+ 5 16494
= 16495 8
+ 16488 1
+ 16376 16402
= 16497 16498
spec 16462 9458 16463
spec 16499 16371 16500
refl 16493
law 16502
subst 16496 16492 16373 16501 16503
+ 16489 1
+ 5 16497
= 16505 16506
spec 22 16485 4535
spec 16507 16371 16508
subst 16491 16493 16374 16504 16509
* 1 16479
* 5 16479
+ 16511 16512
* 5 16482
* 17 16482
+ 16514 16515
= 16516 1
+ 16486 16512
+ 16489 16515
= 16519 16505
= 16515 1
* 5 16478
+ 5251 16522
* 17 16481
+ 9006 16524
= 16525 1
+ 5 16522
+ 17 16524
= 16528 25
+ 7455 1
* 17 16530
+ 16377 70
= 16531 16532
* 127 8
+ 163 701
= 16534 16535
all 16536
spec 74 5 2506
spec 16537 9226 16538
spec 16533 255 16539
refl 16527
law 16541
subst 16529 16522 16370 16540 16542
+ 1 16524
= 16525 16544
spec 53 5 2506
refl 16523
law 16547
subst 16545 5251 5 16546 16548
subst 16526 16527 16371 16543 16549
* 17 371
+ 9006 70
= 16551 16552
spec 16537 51 16538
spec 16553 16478 16554
subst 16521 16523 16371 16550 16555
refl 16518
law 16557
subst 16520 16512 16371 16556 16558
+ 1 16515
= 16516 16560
= 16514 1
* 1 16478
+ 52 16563
* 5 16481
+ 5251 16565
= 16566 1
+ 1 16563
+ 5 16565
= 16569 8
* 5 16530
+ 16376 59
= 16571 16572
spec 73 9226 5261
spec 16573 255 16574
refl 16568
law 16576
subst 16570 16563 16485 16575 16577
+ 1 16565
= 16566 16579
refl 16564
law 16581
subst 16580 52 1 5254 16582
subst 16567 16568 16486 16578 16583
spec 5260 16478 5262
subst 16562 16564 16486 16584 16585
refl 16513
law 16587
subst 16561 16511 16486 16586 16588
subst 16517 16518 16487 16559 16589
* 2398 1
+ 59 70
= 16591 16592
spec 80 1 2506
spec 79 5 16594
spec 16593 16479 16595
subst 16484 16513 16487 16590 16596
subst 16484 16487 16374 16510 16597
* 13 3162
* 2398 15334
= 16600 16591
= 15334 1
+ 16478 51
+ 16481 51
= 16604 1
+ 51 255
+ 9226 16606
+ 7455 371
+ 51 16530
= 16608 16609
+ 16414 8
+ 16414 1
+ 5 16612
= 16611 16613
all 16614
spec 34 9226 2506
spec 16615 51 16616
spec 16610 255 16617
+ 9226 4237
+ 500 51
+ 7455 16620
= 16621 16530
spec 11939 51 11940
refl 16619
law 16624
subst 16622 4237 16606 16623 16625
+ 16481 1
+ 7455 4186
= 16627 16628
+ 16414 5
+ 16630 1
= 16631 16611
all 16632
spec 23 9226 2506
spec 16633 255 16634
spec 16629 51 16635
subst 16605 16619 16607 16626 16636
subst 16605 16607 16479 16618 16637
s 16478
= 1 16604
+ 16478 0
s 16641
+ 16481 0
s 16643
= 16644 208
add0 16478
law 16646
refl 16642
law 16648
subst 16645 16641 16478 16647 16649
addS 16478 0
law 16651
subst 16605 16642 16639 16650 16652
refl 16603
law 16654
subst 16640 16603 16639 16653 16655
= 15334 208
= 15333 1
* 4223 255
* 16606 500
= 16660 1
+ 255 9226
spec 11939 9226 11940
+ 16019 9226
* 51 500
+ 16665 7455
+ 1 7455
= 16666 16667
spec 56 255 2506
refl 16664
law 16670
subst 16668 16019 255 16669 16671
* 16606 1
+ 55 1311
= 16673 16674
spec 3219 142 3220
spec 16675 255 16676
subst 16661 16664 16662 16672 16677
subst 16661 16662 16478 16663 16678
= 15333 11481
= 256 1
= 1 4237
= 4237 1
+ 142 0
s 16684
= 3580 208
add0 142
law 16687
refl 16685
law 16689
subst 16686 16684 142 16688 16690
addS 142 0
law 16692
subst 16683 16685 253 16691 16693
refl 4235
law 16695
subst 16682 4235 253 16694 16696
subst 16681 4235 4223 4240 16697
refl 3161
law 16699
subst 16680 253 4223 16698 16700
subst 16658 16659 16478 16679 16701
refl 3162
law 16703
subst 16657 3161 16478 16702 16704
subst 16602 16639 16603 16656 16705
subst 16602 16603 16479 16638 16706
refl 16599
law 16708
subst 16601 3162 16479 16707 16709
= 16341 15339
refl 16337
law 16712
subst 16711 8 13 5376 16713
subst 16477 16599 16480 16710 16714
subst 16477 16480 16374 16598 16715
refl 16338
law 16717
subst 16476 16337 16374 16716 16718
subst 16369 16375 16367 16475 16719
subst 16368 16338 16367 16720 16718
+ 16364 16486
+ 11460 142
+ 16377 16723
+ 17 16724
+ 16725 16489
= 16726 1
+ 9458 16363
+ 16359 16728
+ 1 16729
+ 5 16730
+ 11592 16724
+ 16376 16732
+ 5 16733
+ 17 16734
= 16735 1
+ 5 16729
+ 1 16737
+ 17 16733
+ 5 16739
= 16740 8
= 16739 1
+ 5 16728
+ 16359 16743
+ 17 16732
+ 16376 16745
= 16746 16395
+ 17 16402
+ 11592 25
= 16748 16749
spec 5221 9458 5222
spec 16750 16363 16751
refl 16744
law 16753
subst 16747 16743 16365 16752 16754
+ 17 16395
+ 16376 25
= 16756 16757
spec 5221 16359 5222
spec 16758 16728 16759
subst 16742 16744 16366 16755 16760
refl 16738
law 16762
subst 16741 16737 16366 16761 16763
spec 32 16729 5223
subst 16736 16738 16367 16764 16765
+ 16363 16486
+ 5 16767
+ 16724 16489
+ 17 16769
= 16770 25
= 16769 1
+ 9458 16362
+ 16359 16773
+ 1 16774
+ 16360 16775
+ 11592 16723
+ 16376 16777
+ 5 16778
+ 16377 16779
= 16780 1
+ 16360 16774
+ 1 16782
+ 16377 16778
+ 5 16784
= 16785 8
= 16784 1
+ 16360 16773
+ 16359 16788
+ 16377 16777
+ 16376 16790
= 16791 16395
+ 16377 16402
+ 16377 1
+ 11592 16794
= 16793 16795
+ 16415 1
+ 5 16797
= 16418 16798
all 16799
spec 34 16360 2506
spec 16800 9458 16801
spec 16796 16362 16802
refl 16789
law 16804
subst 16792 16788 16728 16803 16805
+ 16377 16395
+ 16376 16794
= 16807 16808
spec 16800 16359 16801
spec 16809 16773 16810
subst 16787 16789 16729 16806 16811
refl 16783
law 16813
subst 16786 16782 16729 16812 16814
+ 16377 8
+ 5 16794
= 16816 16817
spec 16800 1 16801
spec 16818 16774 16819
subst 16781 16783 16730 16815 16820
+ 16362 16486
+ 16360 16822
+ 16723 16489
+ 16377 16824
= 16825 16794
= 16824 1
+ 9458 127
+ 16359 16828
+ 1 16829
+ 16361 16830
+ 11592 142
+ 16376 16832
+ 5 16833
+ 11460 16834
= 16835 1
+ 16361 16829
+ 1 16837
+ 11460 16833
+ 5 16839
= 16840 8
= 16839 1
+ 16361 16828
+ 16359 16843
+ 11460 16832
+ 16376 16845
= 16846 16395
+ 11460 16402
+ 11592 16411
= 16848 16849
+ 2973 8
+ 2973 1
+ 5 16852
= 16851 16853
all 16854
spec 34 16361 2506
spec 16855 9458 16856
spec 16850 127 16857
refl 16844
law 16859
subst 16847 16843 16773 16858 16860
+ 11460 16395
+ 16376 16411
= 16862 16863
spec 16855 16359 16856
spec 16864 16828 16865
subst 16842 16844 16774 16861 16866
refl 16838
law 16868
subst 16841 16837 16774 16867 16869
+ 11460 8
+ 5 16411
= 16871 16872
spec 16855 1 16856
spec 16873 16829 16874
subst 16836 16838 16775 16870 16875
+ 127 16486
+ 16361 16877
+ 142 16489
+ 11460 16879
= 16880 16411
= 16879 1
+ 127 16485
+ 1 16883
+ 142 16488
+ 5 16885
= 16886 8
= 16885 1
+ 127 9458
+ 16359 16889
+ 142 11592
+ 16376 16891
= 16892 16395
spec 4492 9458 4493
refl 16890
law 16895
subst 16893 16889 16828 16894 16896
+ 142 16395
+ 16376 143
= 16898 16899
spec 4504 16359 4505
spec 16900 9458 16901
subst 16888 16890 16829 16897 16902
refl 16884
law 16904
subst 16887 16883 16829 16903 16905
spec 4504 1 4505
spec 4230 16485 16907
subst 16882 16884 16830 16906 16908
refl 16878
law 16910
subst 16881 16877 16830 16909 16911
+ 16723 1
+ 11460 143
= 16913 16914
+ 2973 5
+ 16916 1
= 16917 16851
all 16918
spec 23 16361 2506
spec 16919 127 16920
spec 16915 16486 16921
subst 16827 16878 16831 16912 16922
subst 16827 16831 16775 16876 16923
refl 16823
law 16925
subst 16826 16822 16775 16924 16926
+ 16724 1
+ 16377 16913
= 16928 16929
spec 16420 16362 16421
spec 16930 16486 16931
subst 16772 16823 16776 16927 16932
subst 16772 16776 16730 16821 16933
refl 16768
law 16935
subst 16771 16767 16730 16934 16936
+ 16725 1
+ 17 16928
= 16938 16939
spec 16431 16363 16432
spec 16940 16486 16941
subst 16727 16768 16731 16937 16942
subst 16727 16731 16367 16766 16943
+ 16364 16106
+ 16725 16351
= 16946 16938
= 16351 1
* 16479 1
* 16482 5
= 16950 1
* 16478 1
+ 55 16952
* 16481 5
+ 372 16954
= 16955 1
+ 1 16952
+ 5 16954
= 16958 8
= 16954 1
+ 9507 1311
* 7455 5
+ 16962 4764
= 16963 1
+ 16359 1311
+ 16376 4764
= 16966 16395
= 4765 11481
spec 66 255 2506
spec 16968 1 16969
refl 16965
law 16971
subst 16967 1311 9458 16970 16972
= 16963 12581
= 16962 1
* 142 9458
* 255 11592
= 16977 1
* 6413 255
* 16361 1
* 5 1311
= 16980 16981
spec 85 142 9577
spec 16982 255 16983
* 1344 255
* 1309 500
= 16986 11481
spec 9459 1 9460
refl 16985
law 16989
subst 16987 1344 6413 16988 16990
= 1 16986
spec 12964 1 12965
spec 9492 255 16993
subst 16992 16985 16976 16994 16990
subst 16978 16985 16979 16991 16995
subst 16978 16979 16359 16984 16996
* 255 4764
= 16998 1311
refl 9508
law 17000
subst 16999 1311 9458 16970 17001
* 7455 1
* 255 4765
= 17003 17004
spec 12964 255 12965
spec 17005 1 17006
subst 16975 9508 16976 17002 17007
subst 16975 16976 16359 16997 17008
refl 16961
law 17010
subst 16974 9507 16359 17009 17011
subst 16964 16965 16485 16973 17012
* 16481 1
+ 17003 4765
= 17014 17015
* 16630 1
* 16414 1
+ 17018 59
= 17017 17019
all 17020
spec 80 9226 2506
spec 17021 255 17022
spec 17016 1 17023
subst 16960 16961 16485 17013 17024
refl 16957
law 17026
subst 16959 16952 16485 17025 17027
+ 1 16954
= 16955 17029
spec 56 1 2506
refl 16953
law 17032
subst 17030 55 1 17031 17033
subst 16956 16957 16486 17028 17034
* 16482 1
+ 55 17014
= 17036 17037
spec 3219 16478 3220
spec 17038 1 17039
subst 16951 16953 16486 17035 17040
= 16351 64
subst 17042 3162 16479 16707 16354
subst 16948 16949 16486 17041 17043
refl 16945
law 17045
subst 16947 16106 16486 17044 17046
+ 1 16351
= 16357 17048
= 16348 1
= 16348 4491
= 16347 1
= 16347 70
refl 16344
law 17054
subst 17053 3162 16479 16707 17055
subst 17052 16512 16371 16556 17056
refl 16345
law 17058
subst 17051 16344 16371 17057 17059
subst 17050 16398 16364 16435 17060
+ 16345 16106
refl 17062
law 17063
subst 17049 16345 16364 17061 17064
subst 16358 16945 16722 17047 17065
subst 16358 16722 16367 16944 17066
subst 16358 16367 16338 16721 17067
subst 16350 16106 17 16356 17068
subst 16343 16345 500 16346 17069
mp 16339 16340 17070
intro 17071
mp 16336 2506 17072
intro 17073
gen 17074
mp 16331 2506 17075
intro 17076
dne 17077
mp 16328 2506 17078
intro 17079
gen 17080
mp 347 16323 17081
intro 17082
dne 17083
mp 860 16317 17084
intro 17085
intro 17086
intro 17087
gen 17088
gen 17089
gen 17090
gen 17091
gen 17092
mp 870 16310 17093
intro 17094
* 966 1439
+ 127 17096
= 17097 1
* 1 3191
* 127 127
* 17 17100
* 1 17101
+ 17 1575
+ 5 17103
+ 17102 17104
+ 9560 17105
+ 17099 17106
+ 64 17107
* 5 1439
+ 17109 127
* 17110 253
+ 17111 17
= 1 17112
= 17112 1
+ 17102 17103
+ 9560 17115
+ 17099 17116
+ 64 17117
+ 17118 5
* 5 1570
* 142 142
* 127 17121
* 5 17122
+ 127 2231
+ 17123 17124
+ 9463 17125
+ 17120 17126
+ 3298 17127
+ 17128 17
= 17129 1
+ 17117 5
+ 64 17131
+ 17127 17
+ 3298 17133
= 17134 5349
= 17133 1
+ 17116 5
+ 17099 17137
+ 17126 17
+ 17120 17139
+ 17120 1
= 17140 17141
= 17139 1
+ 17115 5
+ 9560 17144
+ 17125 17
+ 9463 17146
+ 9463 1
= 17147 17148
= 17146 1
+ 17103 5
+ 17102 17151
+ 17124 17
+ 17123 17153
+ 17123 1
= 17154 17155
= 17153 1
+ 5 1575
+ 17 17158
+ 127 25
+ 17 128
= 17160 17161
spec 4231 5 4232
spec 17162 1575 17163
+ 17 5391
+ 2231 17
+ 127 17166
= 17167 128
+ 2231 1
+ 1 2231
= 17169 17170
spec 15 1575 2506
spec 17171 5 17172
refl 17165
law 17174
subst 17168 5391 17158 17173 17175
+ 17124 1
+ 127 17169
= 17177 17178
spec 4250 1575 4251
spec 17179 5 17180
subst 17157 17165 17159 17176 17181
subst 17157 17159 17104 17164 17182
refl 17152
law 17184
subst 17156 17151 17104 17183 17185
+ 17125 1
+ 17123 17177
= 17187 17188
* 255 255
* 142 17190
* 17 17191
+ 17192 5
+ 17193 1
+ 17192 8
= 17194 17195
all 17196
spec 23 17102 2506
spec 17197 17103 17198
spec 17189 5 17199
subst 17150 17152 17105 17186 17200
refl 17145
law 17202
subst 17149 17144 17105 17201 17203
+ 17126 1
+ 9463 17187
= 17205 17206
* 17 9226
+ 17208 5
+ 17209 1
+ 17208 8
= 17210 17211
all 17212
spec 23 9560 2506
spec 17213 17115 17214
spec 17207 5 17215
subst 17143 17145 17106 17204 17216
refl 17138
law 17218
subst 17142 17137 17106 17217 17219
+ 17127 1
+ 17120 17205
= 17221 17222
* 17 2234
+ 17224 5
+ 17225 1
+ 17224 8
= 17226 17227
all 17228
spec 23 17099 2506
spec 17229 17116 17230
spec 17223 5 17231
subst 17136 17138 17107 17220 17232
refl 17132
law 17234
subst 17135 17131 17107 17233 17235
+ 17128 1
+ 3298 17221
= 17237 17238
spec 5394 17117 5395
spec 17239 5 17240
subst 17130 17132 17108 17236 17241
= 17112 42
= 17111 1
+ 9560 17
+ 64 17245
* 17246 4168
+ 9463 127
+ 3298 17248
* 17249 4223
= 17250 1
+ 64 17099
+ 17252 17116
+ 3298 17120
+ 17254 1
+ 3298 17141
= 17255 17256
spec 5394 17099 5395
spec 17257 17116 17258
* 64 4168
* 17245 4168
+ 17260 17261
* 3298 4223
* 17248 4223
+ 17263 17264
= 17265 1
+ 17252 17261
+ 17254 17264
= 17268 17255
= 17264 1
+ 9560 17102
+ 17271 17103
+ 9463 17123
+ 17273 1
+ 9463 17155
= 17274 17275
spec 17213 17102 17214
spec 17276 17103 17277
* 9560 4168
* 17 4168
+ 17279 17280
* 9463 4223
* 127 4223
+ 17282 17283
= 17284 1
+ 17271 17280
+ 17273 17283
= 17287 17274
= 17283 1
+ 9006 1575
* 127 51
+ 17291 2231
= 17292 17170
refl 17290
law 17294
subst 17293 9006 17 9007 17295
* 127 371
+ 17291 701
= 17297 17298
= 4741 4746
all 17300
spec 74 17 2506
spec 17301 51 17302
spec 17299 127 17303
subst 17289 17290 17103 17296 17304
refl 17286
law 17306
subst 17288 17280 17103 17305 17307
+ 1 17283
= 17284 17309
= 17282 1
* 9560 51
* 9560 127
+ 17312 17313
* 9463 51
* 9463 142
+ 17315 17316
= 17317 1
+ 9560 17313
+ 9463 17316
= 17320 17148
= 17316 1
* 1575 127
* 1 17323
* 2231 142
* 5 17325
= 17326 59
spec 9629 127 9630
refl 17324
law 17329
subst 17327 17323 17101 17328 17330
* 9463 1
* 5 9627
= 17332 17333
spec 85 1575 9577
spec 17334 127 17335
subst 17322 17324 17102 17331 17336
refl 17319
law 17338
subst 17321 17313 17102 17337 17339
+ 1 17316
= 17317 17341
spec 53 9560 2506
refl 17314
law 17344
subst 17342 17312 9560 17343 17345
subst 17318 17319 17271 17340 17346
* 9463 371
+ 17315 17332
= 17348 17349
* 17208 8
* 17208 5
* 17208 1
+ 17352 17353
= 17351 17354
all 17355
spec 74 9560 2506
spec 17356 51 17357
spec 17350 127 17358
subst 17311 17314 17271 17347 17359
refl 17281
law 17361
subst 17310 17279 17271 17360 17362
subst 17285 17286 17272 17308 17363
* 17248 1
+ 17332 701
= 17365 17366
* 17209 1
+ 17353 59
= 17368 17369
all 17370
spec 80 9560 2506
spec 17371 17 17372
spec 17367 4168 17373
subst 17270 17281 17272 17364 17374
subst 17270 17272 17116 17278 17375
refl 17267
law 17377
subst 17269 17261 17116 17376 17378
+ 1 17264
= 17265 17380
= 17263 1
* 64 51
* 64 127
+ 17383 17384
* 3298 51
* 3298 142
+ 17386 17387
= 17388 1
+ 64 17384
+ 3298 17387
= 17391 5349
* 3298 1
* 5 70
= 17393 17394
spec 85 5 9577
spec 17395 127 17396
refl 17390
law 17398
subst 17392 17384 17099 17397 17399
+ 1 17387
= 17388 17401
spec 53 64 2506
refl 17385
law 17404
subst 17402 17383 64 17403 17405
subst 17389 17390 17252 17400 17406
* 3298 371
+ 17386 17393
= 17408 17409
* 1575 8
* 1575 5
+ 17412 9599
= 17411 17413
all 17414
spec 74 64 2506
spec 17415 51 17416
spec 17410 127 17417
subst 17382 17385 17252 17407 17418
refl 17262
law 17420
subst 17381 17260 17252 17419 17421
subst 17266 17267 17253 17379 17422
* 17249 1
+ 17393 17365
= 17424 17425
* 5391 1
+ 9599 59
= 17427 17428
all 17429
spec 80 64 2506
spec 17430 17245 17431
spec 17426 4168 17432
subst 17251 17262 17253 17423 17433
subst 17251 17253 17118 17259 17434
* 17246 276
* 17249 253
= 17437 17424
= 253 1
= 1 4235
= 4235 1
= 16685 208
refl 4202
law 17443
subst 17442 3760 127 10179 17444
addS 127 0
law 17446
subst 17441 4202 276 17445 17447
refl 4198
law 17449
subst 17440 4198 276 17448 17450
subst 17439 4198 4168 4529 17451
refl 17436
law 17453
subst 17438 276 4168 17452 17454
* 1 253
= 17111 17456
= 17110 1
+ 64 9560
+ 17459 17
+ 3298 9463
+ 17461 1
+ 3298 17148
= 17462 17463
spec 5394 9560 5395
spec 17464 17 17465
= 17110 3202
= 17109 1
* 1 17158
* 5 25
+ 3298 59
= 17470 17471
spec 73 5 5261
spec 17472 1575 17473
= 17109 59
= 1439 1
= 1439 42
refl 839
law 17478
subst 17477 757 1575 9569 17479
subst 17476 5391 17158 17173 17480
refl 842
law 17482
subst 17475 839 17158 17481 17483
subst 17468 17469 17459 17474 17484
refl 843
law 17486
subst 17467 842 17459 17485 17487
subst 17458 17460 17246 17466 17488
refl 844
law 17490
subst 17457 843 17246 17489 17491
subst 17244 17436 17247 17455 17492
subst 17244 17247 17118 17435 17493
refl 845
law 17495
subst 17243 844 17118 17494 17496
subst 17114 17119 17108 17242 17497
subst 17113 845 17108 17498 17496
+ 17102 17158
+ 9560 17500
+ 17099 17501
+ 64 17502
+ 17 17503
+ 17 2231
+ 17123 17505
+ 9463 17506
+ 17120 17507
+ 3298 17508
+ 127 17509
= 17510 1
+ 17 17502
+ 64 17512
+ 127 17508
+ 3298 17514
= 17515 5349
= 17514 1
+ 17 17501
+ 17099 17518
+ 127 17507
+ 17120 17520
= 17521 17141
= 17520 1
+ 17 17500
+ 9560 17524
+ 127 17506
+ 9463 17526
= 17527 17148
= 17526 1
+ 17102 17159
+ 127 17505
+ 17123 17531
= 17532 17155
refl 17530
law 17534
subst 17533 17159 17104 17164 17535
+ 127 17155
+ 17123 128
= 17537 17538
spec 4231 17102 4232
spec 17539 17158 17540
subst 17529 17530 17105 17536 17541
refl 17525
law 17543
subst 17528 17524 17105 17542 17544
+ 127 17148
+ 9463 128
= 17546 17547
spec 4231 9560 4232
spec 17548 17500 17549
subst 17523 17525 17106 17545 17550
refl 17519
law 17552
subst 17522 17518 17106 17551 17553
+ 127 17141
+ 17120 128
= 17555 17556
spec 4231 17099 4232
spec 17557 17501 17558
subst 17517 17519 17107 17554 17559
refl 17513
law 17561
subst 17516 17512 17107 17560 17562
+ 127 5349
+ 3298 128
= 17564 17565
spec 4231 64 4232
spec 17566 17502 17567
subst 17511 17513 17108 17563 17568
= 17097 128
= 17096 1
+ 1 3225
+ 51 17572
* 17573 17158
+ 5 9184
+ 51 17575
* 17576 17505
= 17577 1
+ 17099 17271
+ 64 17579
+ 17158 17580
+ 17120 17273
+ 3298 17582
+ 17505 17583
= 17584 1
+ 17102 1575
+ 9560 17586
+ 17099 17587
+ 64 17588
+ 5 17589
+ 17123 2231
+ 9463 17591
+ 17120 17592
+ 3298 17593
+ 17 17594
= 17595 1
+ 5 17588
+ 64 17597
+ 17 17593
+ 3298 17599
= 17600 5349
= 17599 1
+ 5 17587
+ 17099 17603
+ 17 17592
+ 17120 17605
= 17606 17141
= 17605 1
+ 5 17586
+ 9560 17609
+ 17 17591
+ 9463 17611
= 17612 17148
+ 17 17155
+ 17123 25
= 17614 17615
spec 5221 17102 5222
spec 17616 1575 17617
refl 17610
law 17619
subst 17613 17609 17500 17618 17620
+ 17 17148
+ 9463 25
= 17622 17623
spec 5221 9560 5222
spec 17624 17586 17625
subst 17608 17610 17501 17621 17626
refl 17604
law 17628
subst 17607 17603 17501 17627 17629
+ 17 17141
+ 17120 25
= 17631 17632
spec 5221 17099 5222
spec 17633 17587 17634
subst 17602 17604 17502 17630 17635
refl 17598
law 17637
subst 17601 17597 17502 17636 17638
+ 17 5349
= 17640 5389
spec 5221 64 5222
spec 17641 17588 17642
subst 17596 17598 17503 17639 17643
+ 1575 17580
+ 5 17645
+ 2231 17583
+ 17 17647
= 17648 25
= 17647 1
+ 1575 17579
+ 64 17651
+ 2231 17582
+ 3298 17653
= 17654 5349
= 17653 1
+ 1575 17271
+ 17099 17657
+ 2231 17273
+ 17120 17659
= 17660 17141
= 17659 1
+ 1575 17102
+ 9560 17663
+ 2231 17123
+ 9463 17665
= 17666 17148
spec 17171 17102 17172
refl 17664
law 17669
subst 17667 17663 17586 17668 17670
+ 2231 17148
+ 9463 17169
= 17672 17673
+ 9226 8
+ 9226 1
+ 5 17676
= 17675 17677
all 17678
spec 34 1575 2506
spec 17679 9560 17680
spec 17674 17102 17681
subst 17662 17664 17587 17671 17682
refl 17658
law 17684
subst 17661 17657 17587 17683 17685
+ 2231 17141
+ 17120 17169
= 17687 17688
spec 17679 17099 17680
spec 17689 17271 17690
subst 17656 17658 17588 17686 17691
refl 17652
law 17693
subst 17655 17651 17588 17692 17694
+ 2231 5349
+ 3298 17169
= 17696 17697
spec 17679 64 17680
spec 17698 17579 17699
subst 17650 17652 17589 17695 17700
refl 17646
law 17702
subst 17649 17645 17589 17701 17703
+ 17505 1
+ 17 17169
= 17705 17706
spec 16431 1575 16432
spec 17707 17580 17708
subst 17585 17646 17590 17704 17709
subst 17585 17590 17503 17644 17710
* 51 17158
* 17572 17158
+ 17712 17713
* 51 17505
* 17575 17505
+ 17715 17716
= 17717 1
+ 17158 17713
+ 17505 17716
= 17720 17705
= 17716 1
+ 17099 17102
+ 17459 17723
+ 17120 17123
+ 17461 17725
= 17726 1
+ 9560 17723
+ 64 17728
+ 9463 17725
+ 3298 17730
= 17731 5349
+ 9463 17141
+ 17120 17148
= 17733 17734
+ 17208 1
+ 5 17736
= 17211 17737
all 17738
spec 34 9560 2506
spec 17739 17099 17740
spec 17735 17102 17741
refl 17729
law 17743
subst 17732 17728 17579 17742 17744
spec 17464 17723 17465
subst 17727 17729 17580 17745 17746
* 3225 17158
+ 17469 17748
* 5 17505
* 9184 17505
+ 17750 17751
= 17752 1
+ 17459 17748
+ 17461 17751
= 17755 17462
= 17751 1
* 3225 5
* 3225 1575
+ 17758 17759
* 9184 17
* 9184 2231
+ 17761 17762
= 17763 1
+ 17099 17759
+ 17120 17762
= 17766 17141
= 17762 1
* 127 1575
* 1 17769
* 142 2231
* 5 17771
= 17772 59
= 17771 1
* 757 127
* 1438 142
= 17776 6413
refl 17775
law 17778
subst 17777 757 1575 9569 17779
= 1 17776
* 142 701
= 9547 17782
spec 9493 17 9494
spec 17783 127 17784
subst 17781 17775 17769 17785 17779
subst 17774 17775 17323 17780 17786
subst 17774 17323 17101 17328 17787
refl 17770
law 17789
subst 17773 17769 17101 17788 17790
spec 9576 1575 9578
subst 17768 17770 17102 17791 17792
refl 17765
law 17794
subst 17767 17759 17102 17793 17795
+ 1 17762
= 17763 17797
= 17761 1
* 1 163
* 5 161
= 17801 59
refl 17800
law 17803
subst 17802 163 3191 6416 17804
spec 9576 5 9578
subst 17799 17800 17099 17805 17806
refl 17760
law 17808
subst 17798 17758 17099 17807 17809
subst 17764 17765 17723 17796 17810
* 9184 25
+ 17761 9574
= 17812 17813
* 1565 8
* 1565 5
* 1565 1
+ 17816 17817
= 17815 17818
all 17819
spec 74 3225 2506
spec 17820 5 17821
spec 17814 1575 17822
subst 17757 17760 17723 17811 17823
refl 17754
law 17825
subst 17756 17748 17723 17824 17826
+ 1 17751
= 17752 17828
refl 17749
law 17830
subst 17829 17469 17459 17474 17831
subst 17753 17754 17724 17827 17832
* 17575 1
+ 59 9574
= 17834 17835
spec 79 3225 16594
spec 17836 17158 17837
subst 17722 17749 17724 17833 17838
subst 17722 17724 17580 17747 17839
refl 17719
law 17841
subst 17721 17713 17580 17840 17842
+ 1 17716
= 17717 17844
= 17715 1
* 51 1575
+ 372 17847
* 51 2231
+ 3206 17849
= 17850 1
+ 5 17847
+ 17 17849
= 17853 25
spec 56 1575 2506
refl 17852
law 17856
subst 17854 17847 1575 17855 17857
+ 1 17849
= 17850 17859
refl 17848
law 17861
subst 17860 372 5 3315 17862
subst 17851 17852 17158 17858 17863
* 51 25
+ 3206 55
= 17865 17866
spec 5294 5 5295
spec 17867 1575 17868
subst 17846 17848 17158 17864 17869
refl 17714
law 17871
subst 17845 17712 17158 17870 17872
subst 17718 17719 17581 17843 17873
* 17576 1
+ 55 17834
= 17875 17876
spec 3219 17572 3220
spec 17877 17158 17878
subst 17578 17714 17581 17874 17879
subst 17578 17581 17503 17711 17880
* 17573 839
* 17576 1439
= 17883 17875
refl 17882
law 17885
subst 17884 839 17158 17481 17886
* 1 1439
= 17096 17888
= 966 1
+ 17572 51
+ 17575 51
= 17892 1
+ 51 3225
+ 1 17894
spec 4522 3225 4524
+ 3225 51
+ 1 17897
+ 9184 51
+ 5 17899
= 17900 8
+ 9184 1
+ 1 9184
= 17902 17903
spec 15 3225 2506
spec 17904 51 17905
refl 17898
law 17907
subst 17901 17897 17894 17906 17908
+ 17575 1
+ 5 17902
= 17910 17911
spec 22 3225 4535
spec 17912 51 17913
subst 17893 17898 17895 17909 17914
subst 17893 17895 17573 17896 17915
s 17572
= 1 17892
+ 17572 0
s 17919
+ 17575 0
s 17921
= 17922 208
add0 17572
law 17924
refl 17920
law 17926
subst 17923 17919 17572 17925 17927
addS 17572 0
law 17929
subst 17893 17920 17917 17928 17930
refl 17891
law 17932
subst 17918 17891 17917 17931 17933
= 966 208
= 261 1
* 4168 1
* 4223 5
= 17938 1
+ 55 701
+ 372 1342
= 17941 1
+ 1 701
+ 5 1342
= 17944 8
refl 17943
law 17946
subst 17945 701 3225 9583 17947
+ 1 1342
= 17941 17949
refl 17940
law 17951
subst 17950 55 1 17031 17952
subst 17942 17943 17572 17948 17953
* 4223 1
+ 55 1344
= 17955 17956
spec 3219 127 3220
spec 17957 1 17958
subst 17939 17940 17572 17954 17959
= 261 64
refl 281
law 17962
subst 17961 276 4168 17452 17963
subst 17936 17937 17572 17960 17964
refl 838
law 17966
subst 17935 281 17572 17965 17967
subst 17890 17917 17891 17934 17968
subst 17890 17891 17573 17916 17969
refl 840
law 17971
subst 17889 838 17573 17970 17972
subst 17571 17882 17574 17887 17973
subst 17571 17574 17503 17881 17974
refl 841
law 17976
subst 17570 840 17503 17975 17977
subst 17098 17504 17108 17569 17978
subst 17098 17108 845 17499 17979
gen 17980
gen 17981
gen 17982
gen 17983
mp 850 17095 17984
intro 17985
imp 819 15897
all 17987
imp 17988 89
all 17989
imp 17990 89
imp 219 17991
all 17992
spec 17992 1 2506
spec 107 1 2506
mp 107 17994 17995
intro 17996
imp 293 15897
all 17998
imp 17999 89
all 18000
imp 18001 89
imp 249 18002
imp 17992 18003
all 18004
= 7 0
imp 18006 89
all 18007
imp 18008 89
imp 18009 828
all 18010
imp 18011 89
all 18012
imp 18013 89
imp 112 18014
ind 17992
s 3195
* 18017 1
* 309 0
s 18019
= 18018 18020
imp 18021 89
all 18022
imp 18023 89
imp 18009 18024
all 18025
spec 18012 0 2506
spec 196 1 2506
imp 112 201
imp 390 18029
spec 6925 0 6926
spec 18030 1 18031
mp 18009 18032 2506
mp 112 18033 6994
mp 195 18028 18034
intro 18035
dne 18036
intro 18037
gen 18038
mp 18026 18027 18039
intro 18040
intro 18041
mp 18015 18016 18042
spec 15840 5 15841
mp 117 18044 6931
mp 249 18045 2506
mp 219 2506 18046
* 15334 17
s 18048
= 15907 18049
imp 18050 89
all 18051
imp 18052 89
imp 9777 18053
all 18054
imp 18055 89
all 18056
imp 18057 89
= 3027 16107
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
all 18063
* 890 5
= 18065 16119
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 1406 18072
imp 16053 18073
imp 15332 18074
imp 9834 18075
imp 10682 395
imp 692 18077
all 18078
* 985 5
s 16145
= 18080 18081
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 249 18088
imp 9764 18089
imp 18079 18090
imp 9863 18091
all 18092
imp 772 510
imp 692 18094
all 18095
* 1017 5
* 14601 1
s 18098
= 18097 18099
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
all 18104
imp 18105 89
imp 249 18106
imp 779 18107
imp 18096 18108
imp 9901 18109
all 18110
all 18111
spec 800 127 2506
spec 18112 17 18113
spec 18093 17 18114
spec 18076 5 18115
mp 768 18116 2506
mp 775 18117 2506
spec 107 17 2506
mp 9662 18118 18119
mp 1038 18120 2506
* 16250 17
s 18122
= 16278 18123
imp 18124 89
all 18125
imp 18126 89
imp 12834 18127
all 18128
imp 18129 89
all 18130
imp 18131 89
= 7 501
imp 18133 89
all 18134
imp 18135 89
* 15591 1
* 15622 17
s 18138
= 18137 18139
imp 18140 89
all 18141
imp 18142 89
imp 18136 18143
all 18144
imp 18145 89
all 18146
imp 18147 89
* 142 18123
+ 18149 17
* 16250 18150
s 18151
= 16278 18152
imp 18153 89
all 18154
imp 18155 89
imp 12834 18156
all 18157
* 17 16107
+ 18159 1
spec 18146 18160 2506
* 1017 1
= 18162 5
imp 18163 89
all 18164
imp 18165 89
s 16351
* 15961 18167
* 127 18167
+ 18169 5
* 15334 18170
s 18171
= 1 18152
* 16250 1
s 18174
* 142 18175
+ 18176 1
* 16250 18177
s 18178
* 16252 18175
= 18179 18180
* 15622 1
s 18182
* 5 18183
+ 18184 1
* 15622 18185
s 18186
* 15622 5
s 18188
* 18189 18183
= 18187 18190
all 18191
spec 811 15334 2506
spec 18192 127 18193
spec 18181 5 18194
refl 18172
law 18196
subst 18173 18172 18168 18195 18197
imp 2808 89
* 16252 18123
= 16278 18200
imp 18201 89
all 18202
imp 18203 89
* 15622 255
s 18205
= 18162 18206
imp 18207 89
all 18208
imp 18209 89
* 18206 5
= 18162 18211
imp 18212 89
all 18213
imp 18214 89
imp 18210 18215
= 16202 17
imp 18217 89
all 18218
imp 18219 89
= 16202 69
imp 18221 89
all 18222
imp 18223 89
imp 18220 18224
all 18225
* 208 500
s 18227
spec 712 18228 2506
spec 18226 15961 18229
spec 18216 18167 18230
= 18137 18206
imp 18232 89
all 18233
imp 18234 89
imp 5571 18235
spec 18236 1 2506
spec 225 1 2506
spec 224 142 18238
spec 714 142 9778
mp 12834 18240 2506
mp 14747 18239 18241
mp 18199 18242 2506
mp 1447 18237 18243
mp 16282 18231 18244
mp 18204 2506 18245
intro 18246
* 15622 127
s 18248
* 18206 18249
= 18137 18250
imp 18251 89
all 18252
imp 18253 89
subst 1153 1 142 2506 10964
* 501 506
s 18256
* 18257 1
= 18258 5
imp 18259 89
all 18260
imp 18261 89
* 18167 15961
= 1 18200
* 16252 1
* 1 16252
= 18265 18266
spec 66 15961 2506
spec 18267 18167 18268
refl 18168
law 18270
subst 18264 18168 18263 18269 18271
* 14571 1
= 18273 18123
imp 18274 89
all 18275
imp 18276 89
= 18258 18249
imp 18278 89
all 18279
imp 18280 89
* 18249 5
= 18258 18282
imp 18283 89
all 18284
imp 18285 89
imp 18281 18286
* 1115 555
s 18288
* 18289 1
= 18290 17
imp 18291 89
all 18292
imp 18293 89
= 18290 69
imp 18295 89
all 18296
imp 18297 89
imp 18294 18298
all 18299
spec 712 14543 2506
spec 18300 18167 18301
spec 18287 15961 18302
* 14543 17
= 18304 18167
spec 18275 17 2506
mp 18305 18306 2506
intro 18307
mp 18277 18303 18308
subst 18262 18263 18168 18272 18309
subst 18254 142 1 18255 18310
mp 18204 2506 18311
intro 18312
mp 18199 18247 18313
intro 18314
dne 18315
subst 18166 18168 18172 18198 18316
intro 18317
gen 18318
mp 18158 18161 18319
intro 18320
mp 18148 2506 18321
intro 18322
gen 18323
mp 18061 2506 18324
intro 18325
dne 18326
mp 18132 2506 18327
intro 18328
gen 18329
mp 18064 18121 18330
intro 18331
dne 18332
mp 18058 2506 18333
intro 18334
gen 18335
mp 17990 18047 18336
intro 18337
dne 18338
intro 18339
intro 18340
gen 18341
mp 18005 18043 18342
mp 17993 17997 18343
intro 18344
intro 18345
gen 18346
gen 18347
mp 837 17986 18348
intro 18349
* 17 5990
+ 18351 5
* 127 18352
s 18353
= 18354 1
* 17 17
* 5 18356
* 1 18357
+ 3188 3298
+ 18358 18359
+ 51 18360
s 757
* 18362 5990
= 1 18363
= 18363 1
+ 51 3298
* 18366 5992
+ 51 1575
* 18368 6434
= 18369 1
+ 18358 3298
+ 5992 18371
* 5 17101
+ 18373 1575
+ 6434 18374
= 18375 1
+ 3188 18371
+ 51 18377
+ 3191 18374
+ 51 18379
= 18380 371
+ 18373 1
+ 3191 18382
+ 18373 5997
= 18383 18384
+ 1570 8
= 18386 6446
all 18387
spec 34 3188 2506
spec 18388 18358 18389
spec 18385 3298 18390
refl 18378
law 18392
subst 18381 18377 18360 18391 18393
+ 6434 1
= 18395 6339
spec 5234 3188 5235
spec 18396 18371 18397
subst 18376 18378 18361 18394 18398
* 51 5992
* 3298 5992
+ 18400 18401
* 51 6434
* 1575 6434
+ 18403 18404
= 18405 1
+ 5992 18401
+ 6434 18404
= 18408 18395
= 18404 1
+ 3298 18358
+ 1 1575
= 5353 18412
spec 15 3298 2506
spec 18413 18358 18414
* 3298 3188
+ 17386 18416
* 1575 51
* 1575 3191
+ 18418 18419
= 18420 1
+ 3298 18416
+ 1575 18419
= 18423 5353
= 18419 1
* 1 18356
* 5 18426
* 5 17100
* 17 18428
= 18429 1
* 64 18356
spec 17395 18356 17396
* 59 18356
* 69 17100
* 1 17100
= 18434 18435
= 70 3188
spec 66 5 2506
spec 18437 1 18438
refl 18433
law 18440
subst 18436 59 64 18439 18441
= 1 18434
spec 9478 1 9479
spec 84 18356 18444
subst 18443 18433 18427 18445 18441
subst 18430 18433 18431 18442 18446
subst 18430 18431 18358 18432 18447
* 17 3188
* 5 18449
* 127 3191
* 17 18451
= 18452 70
= 18451 1
* 3188 17
spec 9606 17 9607
* 70 17
* 163 127
= 18458 3225
refl 18457
law 18460
subst 18459 70 3188 6004 18461
= 1 18458
spec 9477 17 9617
subst 18463 18457 18449 18464 18461
subst 18454 18457 18455 18462 18465
subst 18454 18455 18426 18456 18466
refl 18450
law 18468
subst 18453 18449 18426 18467 18469
spec 11598 3188 11599
subst 18425 18450 18427 18470 18471
subst 18425 18427 18358 18448 18472
refl 18422
law 18474
subst 18424 18416 18358 18473 18475
+ 1 18419
= 18420 18477
spec 53 3298 2506
refl 18417
law 18480
subst 18478 17386 3298 18479 18481
subst 18421 18422 18411 18476 18482
* 1575 371
+ 18418 9599
= 18484 18485
* 2231 8
+ 9465 9627
= 18487 18488
all 18489
spec 74 3298 2506
spec 18490 51 18491
spec 18486 3188 18492
subst 18410 18417 18411 18483 18493
subst 18410 18411 18371 18415 18494
refl 18407
law 18496
subst 18409 18401 18371 18495 18497
+ 1 18404
= 18405 18499
= 18403 1
* 51 3188
+ 5271 18502
* 51 3191
+ 5271 18504
= 18505 1
+ 51 18502
+ 51 18504
= 18508 371
spec 56 3188 2506
refl 18507
law 18511
subst 18509 18502 3188 18510 18512
+ 1 18504
= 18505 18514
refl 18503
law 18516
subst 18515 5271 51 5283 18517
subst 18506 18507 5992 18513 18518
spec 5290 3188 5296
subst 18501 18503 5992 18519 18520
refl 18402
law 18522
subst 18500 18400 5992 18521 18523
subst 18406 18407 18372 18498 18524
* 18368 1
+ 55 9599
= 18526 18527
spec 3219 3298 3220
spec 18528 5992 18529
subst 18370 18402 18372 18525 18530
subst 18370 18372 18361 18399 18531
* 18366 802
* 18368 5990
= 18534 18526
refl 18533
law 18536
subst 18535 802 5992 6035 18537
* 1 5990
= 18363 18539
= 18362 1
+ 3298 51
spec 18413 51 18414
s 3298
+ 1575 51
= 1 18545
= 18545 1
+ 3298 0
s 18548
+ 1575 0
s 18550
= 18551 208
add0 3298
law 18553
refl 18549
law 18555
subst 18552 18548 3298 18554 18556
addS 3298 0
law 18558
subst 18547 18549 18544 18557 18559
refl 18542
law 18561
subst 18546 18542 18544 18560 18562
= 18362 208
refl 807
law 18565
subst 18564 69 3298 8853 18566
subst 18541 18544 18542 18563 18567
subst 18541 18542 18366 18543 18568
refl 808
law 18570
subst 18540 807 18366 18569 18571
subst 18365 18533 18367 18538 18572
subst 18365 18367 18361 18532 18573
subst 18364 808 18361 18574 18571
+ 18360 51
+ 3191 1575
+ 18373 18577
+ 18578 51
= 18579 1
+ 51 18359
+ 18358 18581
+ 18373 371
+ 51 18382
= 18583 18584
* 17 17122
+ 18586 8
+ 18586 1
+ 5 18588
= 18587 18589
all 18590
spec 34 18358 2506
spec 18591 51 18592
spec 18585 18359 18593
+ 18359 51
+ 18358 18595
+ 18577 51
+ 18373 18597
= 18598 18382
= 18597 1
+ 3188 18366
= 6333 6339
spec 18388 51 18389
spec 18602 3298 18603
+ 3188 18542
+ 3191 18545
= 18606 5997
refl 18605
law 18608
subst 18607 18542 18366 18543 18609
+ 18577 1
+ 3191 5353
= 18611 18612
+ 6340 1
= 18614 18386
all 18615
spec 23 3188 2506
spec 18616 3298 18617
spec 18613 51 18618
subst 18600 18605 18601 18610 18619
subst 18600 18601 18581 18604 18620
refl 18596
law 18622
subst 18599 18595 18581 18621 18623
+ 18578 1
+ 18373 18611
= 18625 18626
+ 18586 5
+ 18628 1
= 18629 18587
all 18630
spec 23 18358 2506
spec 18631 18359 18632
spec 18627 51 18633
subst 18580 18596 18582 18624 18634
subst 18580 18582 18361 18594 18635
s 18360
= 1 18579
+ 18360 0
s 18639
+ 18578 0
s 18641
= 18642 208
add0 18360
law 18644
refl 18640
law 18646
subst 18643 18639 18360 18645 18647
addS 18360 0
law 18649
subst 18580 18640 18637 18648 18650
refl 18576
law 18652
subst 18638 18576 18637 18651 18653
= 18354 208
= 18353 1
* 1 3298
+ 18657 5
+ 1 18658
* 17 18659
* 5 1575
+ 18661 17
+ 5 18662
* 127 18663
= 18664 1
* 17 18658
+ 70 18666
* 127 18662
+ 163 18668
= 18669 1
+ 3188 18666
+ 3191 18668
= 18672 5997
= 18668 1
* 17 18657
+ 18675 69
* 127 18661
+ 18677 757
= 18678 1
+ 18358 69
+ 18373 757
= 18681 18382
refl 18680
law 18683
subst 18682 69 3298 8853 18684
+ 1 757
= 18678 18686
= 18677 1
* 17 3298
* 1 18689
* 5 17769
= 18691 59
= 17769 1
* 3298 17
spec 11598 17 11599
* 69 17
= 17775 3225
refl 18696
law 18698
subst 18697 69 3298 8853 18699
= 1 17775
spec 11608 17 11609
subst 18701 18696 18689 18702 18699
subst 18693 18696 18694 18700 18703
subst 18693 18694 18357 18695 18704
refl 18690
law 18706
subst 18692 18689 18357 18705 18707
* 3188 3298
spec 9606 3298 9607
* 70 3298
* 163 1575
= 18712 9560
refl 18711
law 18714
subst 18713 70 3188 6004 18715
= 1 18712
spec 9477 3298 9617
subst 18717 18711 18675 18718 18715
subst 18688 18711 18709 18716 18719
subst 18688 18709 18690 18710 18720
subst 18688 18690 18358 18708 18721
refl 18676
law 18723
subst 18687 18675 18358 18722 18724
subst 18679 18680 18371 18685 18725
+ 18661 1
* 127 18727
+ 18677 701
= 18728 18729
spec 17301 18657 17302
spec 18730 5 18731
subst 18674 18676 18371 18726 18732
refl 18671
law 18734
subst 18673 18666 18371 18733 18735
+ 1 18668
= 18669 18737
refl 18667
law 18739
subst 18738 70 3188 6004 18740
subst 18670 18671 18377 18736 18741
spec 17301 1 17302
spec 16536 18658 18743
subst 18665 18667 18377 18742 18744
subst 18665 18377 18360 18391 18745
= 18353 701
= 18352 1
+ 18658 1
+ 18662 5
= 18750 1
+ 18657 13
+ 18661 8
+ 5 18727
= 18753 18754
* 17 2231
+ 18756 8
+ 18756 1
+ 5 18758
= 18757 18759
all 18760
spec 34 18657 2506
spec 18761 1 18762
spec 18755 5 18763
+ 18657 8
+ 18661 18
= 18766 18727
refl 18765
law 18768
subst 18767 8 13 5376 18769
+ 18662 1
+ 18661 25
= 18771 18772
+ 18756 5
+ 18774 1
= 18775 18757
all 18776
spec 23 18657 2506
spec 18777 5 18778
spec 18773 1 18779
subst 18751 18765 18752 18770 18780
subst 18751 18752 18659 18764 18781
= 18352 13
= 18351 1
* 5 5992
* 17 6434
= 18786 1
+ 5 18657
spec 3308 18657 3309
* 5 3188
+ 5251 18790
* 17 3191
+ 9006 18792
= 18793 1
+ 5 18790
+ 17 18792
= 18796 25
= 18792 1
* 64 17
spec 17395 17 17396
* 59 17
* 69 127
= 18802 3225
refl 18801
law 18804
subst 18803 59 64 18439 18805
= 1 18802
spec 84 17 18444
subst 18807 18801 18790 18808 18805
subst 18798 18801 18799 18806 18809
subst 18798 18799 18657 18800 18810
refl 18795
law 18812
subst 18797 18790 18657 18811 18813
+ 1 18792
= 18793 18815
refl 18791
law 18817
subst 18816 5251 5 16546 18818
subst 18794 18795 18788 18814 18819
spec 16553 3188 16554
subst 18787 18791 18788 18820 18821
subst 18787 18788 18658 18789 18822
= 18351 70
refl 803
law 18825
subst 18824 802 5992 6035 18826
subst 18784 18785 18658 18823 18827
refl 804
law 18829
subst 18783 803 18658 18828 18830
subst 18748 18749 18659 18782 18831
refl 805
law 18833
subst 18747 804 18659 18832 18834
subst 18656 18660 18360 18746 18835
refl 806
law 18837
subst 18655 805 18360 18836 18838
subst 18355 18637 18576 18654 18839
subst 18355 18576 18361 18636 18840
subst 18355 18361 808 18575 18841
gen 18842
gen 18843
gen 18844
mp 812 18350 18845
intro 18846
* 13644 5
* 14543 1
s 18849
= 18848 18850
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
= 58 255
imp 18858 89
all 18859
spec 15331 208 2506
spec 475 1 2506
mp 475 18861 18862
= 128 142
imp 18864 89
all 18865
imp 18866 89
spec 9785 127 9786
= 7604 17
spec 817 5 2506
+ 183 5
= 1 18871
= 18871 1
+ 4166 5
= 18874 1
spec 5231 1 5236
subst 18875 4521 5338 5379 18876
= 18871 13
refl 7
law 18879
subst 18878 6 3199 5323 18880
subst 18873 5232 5338 18877 18881
subst 18872 7 5338 18882 18880
subst 7607 5338 7 18883 7614
subst 7607 7 17 2506 18884
mp 18869 18870 18885
intro 18886
mp 819 18868 18887
mp 18867 18888 2506
mp 1406 18863 18889
* 15473 5
s 18273
= 18891 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
* 13644 1
* 13643 13643
* 13643 18901
s 18902
= 18900 18903
imp 18904 89
all 18905
= 371 13643
imp 18907 89
all 18908
imp 18909 89
spec 755 780 2506
= 371 261
imp 18912 89
all 18913
imp 18914 89
imp 692 18915
imp 10631 18916
spec 699 183 2506
spec 18917 255 18918
mp 10627 18919 16084
mp 9863 18920 2506
mp 18910 18911 18921
* 256 506
s 18923
* 18924 5
s 18258
= 18925 18926
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
* 253 17
* 253 15472
* 18934 18935
+ 18936 5
* 15473 18937
= 18938 18892
imp 18939 89
all 18940
imp 18941 89
* 276 13643
* 3101 18943
+ 18944 1
spec 18931 18945 2506
* 13644 18945
* 14543 18944
s 18948
= 18947 18949
spec 18940 18944 2506
= 18938 1
* 13644 18944
+ 18953 18900
* 15473 18936
+ 18955 18891
= 18956 1
+ 18953 18903
* 15472 15472
* 15472 18959
s 18960
+ 18955 18961
= 18962 1
* 889 18944
s 18964
+ 18953 18965
* 14456 18936
s 18967
+ 18955 18968
= 18969 1
+ 13644 889
* 18971 18944
s 18972
+ 15473 14456
* 18974 18936
s 18975
* 1 18936
s 18977
= 18976 18978
= 1 14571
= 14571 1
+ 276 183
* 18982 500
s 18983
+ 253 276
* 18985 391
s 18986
= 18987 1
+ 13643 889
s 18989
= 1 18974
+ 15473 1
+ 15472 1
s 18993
= 18992 18994
spec 11 13643 2506
spec 18995 889 18996
refl 18971
law 18998
subst 18991 18971 18990 18997 18999
= 18987 208
* 18985 1
+ 264 281
= 19002 19003
+ 256 5
* 19005 1
* 256 1
+ 19007 59
= 19006 19008
all 19009
spec 80 276 2506
spec 19010 183 19011
spec 19004 500 19012
refl 18984
law 19014
subst 19001 18983 18989 19013 19015
subst 18988 18990 18971 19000 19016
s 7459
= 14571 19018
+ 276 17
s 19020
= 1 18985
addS 276 17
law 19023
refl 18982
law 19025
subst 19022 18982 19021 19024 19026
= 256 208
+ 253 127
= 1 19029
refl 19020
law 19031
subst 19030 19020 142 2506 19032
refl 253
law 19034
subst 19028 142 19020 19033 19035
subst 16681 19021 18982 19027 19036
refl 14543
law 19038
subst 19019 253 18982 19037 19039
subst 18981 18984 18971 19017 19040
subst 18980 14543 18971 19041 19039
refl 18973
law 19043
subst 18979 18971 14543 19042 19044
+ 18953 18964
s 19046
+ 18955 18967
s 19048
= 19049 208
= 1 18975
* 18974 1
* 15473 1
* 14456 1
+ 19053 19054
= 19052 19055
+ 18924 5
* 19057 1
* 18924 1
+ 19059 59
= 19058 19060
all 19061
spec 80 13644 2506
spec 19062 889 19063
spec 19056 18944 19064
refl 18972
law 19066
subst 19051 18972 19046 19065 19067
refl 19047
law 19069
subst 19050 19046 18972 19068 19070
addS 18953 18964
law 19072
subst 18970 19047 18973 19071 19073
subst 18970 18973 18949 19045 19074
+ 18955 208
= 18962 19076
= 1 18967
= 18967 1
* 183 3101
* 500 18943
* 19080 19081
* 391 18935
* 1 19083
= 19084 18960
* 276 18934
= 1 19086
= 19086 1
* 276 10703
* 276 17
* 253 19090
= 19091 264
refl 19089
law 19093
subst 19092 10703 500 2506 19094
+ 18661 3191
+ 3298 19096
+ 5 19097
= 1 19091
= 19091 1
* 4168 5203
* 4223 17103
= 19102 1
+ 5203 19096
+ 17103 1
+ 17 5353
= 19105 19106
spec 16431 3298 16432
spec 19107 19096 19108
* 51 5203
* 127 5203
+ 19110 19111
* 51 17103
* 142 17103
+ 19113 19114
= 19115 1
+ 5203 19111
+ 17103 19114
= 19118 19105
= 19114 1
+ 3191 18661
spec 6345 18661 6346
* 127 3298
+ 163 19123
* 142 1575
+ 161 19125
= 19126 1
+ 3191 19123
+ 1570 19125
= 19129 6343
= 19125 1
* 5 757
* 17 1438
= 19133 70
refl 19132
law 19135
subst 19134 757 1575 9569 19136
* 3191 17
spec 9474 17 9480
* 163 17
* 161 127
= 19141 3225
refl 19140
law 19143
subst 19142 163 3191 6416 19144
= 1 19141
spec 9489 17 9495
subst 19146 19140 19123 19147 19144
subst 19131 19140 19138 19145 19148
subst 19131 19138 19132 19139 19149
subst 19131 19132 18661 19137 19150
refl 19128
law 19152
subst 19130 19123 18661 19151 19153
+ 1 19125
= 19126 19155
refl 19124
law 19157
subst 19156 163 3191 6416 19158
subst 19127 19128 19121 19154 19159
* 142 25
+ 161 1344
= 19161 19162
* 255 8
+ 1309 1311
= 19164 19165
all 19166
spec 74 127 2506
spec 19167 5 19168
spec 19163 3298 19169
subst 19120 19124 19121 19160 19170
subst 19120 19121 19096 19122 19171
refl 19117
law 19173
subst 19119 19111 19096 19172 19174
+ 1 19114
= 19115 19176
= 19113 1
* 51 3298
+ 372 19179
+ 3206 17847
= 19181 1
+ 5 19179
+ 17 17847
= 19184 25
spec 56 3298 2506
refl 19183
law 19187
subst 19185 19179 3298 19186 19188
+ 1 17847
= 19181 19190
refl 19180
law 19192
subst 19191 372 5 3315 19193
subst 19182 19183 5203 19189 19194
spec 17867 3298 17868
subst 19178 19180 5203 19195 19196
refl 19112
law 19198
subst 19177 19110 5203 19197 19199
subst 19116 19117 19104 19175 19200
spec 17957 5203 17958
subst 19103 19112 19104 19201 19202
subst 19103 19104 19098 19109 19203
* 4168 10703
* 4223 19090
= 19206 17955
= 19090 1
* 4166 5
* 4168 17
= 19210 1
+ 372 69
+ 3206 757
= 19213 1
+ 5 69
+ 17 757
= 19216 25
refl 19215
law 19218
subst 19217 69 3298 8853 19219
= 19213 18686
refl 19212
law 19222
subst 19221 372 5 3315 19223
subst 19214 19215 5203 19220 19224
= 17937 17940
spec 3219 17 3220
spec 19226 5 19227
subst 19211 19212 5203 19225 19228
= 19090 3188
refl 10703
law 19231
subst 19230 183 4166 4213 19232
subst 19208 19209 5203 19229 19233
refl 19205
law 19235
subst 19207 10703 5203 19234 19236
* 1 19090
= 19091 19238
subst 19239 276 4168 17452 19094
subst 19100 19205 19101 19237 19240
subst 19100 19101 19098 19204 19241
subst 19099 19089 19098 19242 19094
+ 5 3191
* 4166 19244
+ 17 1570
* 4168 19246
= 19247 1
+ 3298 18661
+ 19244 19249
+ 1575 18756
+ 19246 19251
= 19252 1
+ 3191 19249
+ 5 19254
+ 1570 19251
+ 17 19256
= 19257 25
= 19256 1
+ 3298 19121
+ 1570 18756
+ 1575 19261
= 19262 5353
refl 19260
law 19264
subst 19263 19121 19096 19122 19265
+ 1570 5353
+ 1575 6343
= 19267 19268
spec 6358 3298 6359
spec 19269 18661 19270
subst 19259 19260 19097 19266 19271
refl 19255
law 19273
subst 19258 19254 19097 19272 19274
+ 19246 1
+ 17 6343
= 19276 19277
spec 16431 3191 16432
spec 19278 19249 19279
subst 19253 19255 19098 19275 19280
* 51 19244
* 17 19244
+ 19282 19283
* 51 19246
* 127 19246
+ 19285 19286
= 19287 1
+ 19244 19283
+ 19246 19286
= 19290 19276
= 19286 1
+ 69 18792
* 127 1570
+ 757 19294
= 19295 1
+ 3298 18792
+ 1575 19294
= 19298 5353
= 19294 1
* 3298 127
spec 11598 127 11599
* 757 142
= 19303 6413
refl 18802
law 19305
subst 19304 69 3298 8853 19306
= 1 19303
spec 11608 127 11609
subst 19308 18802 18792 19309 19306
subst 19300 18802 19301 19307 19310
subst 19300 19301 18661 19302 19311
refl 19297
law 19313
subst 19299 18792 18661 19312 19314
+ 1 19294
= 19295 19316
refl 19293
law 19318
subst 19317 69 3298 8853 19319
subst 19296 19297 19249 19315 19320
* 127 25
+ 757 701
= 19322 19323
spec 17301 5 17302
spec 19324 3191 19325
subst 19292 19293 19249 19321 19326
refl 19289
law 19328
subst 19291 19283 19249 19327 19329
+ 1 19286
= 19287 19331
= 19285 1
+ 372 18504
* 51 1570
+ 3206 19335
= 19336 1
+ 5 18504
+ 17 19335
= 19339 25
spec 56 3191 2506
refl 19338
law 19342
subst 19340 18504 3191 19341 19343
+ 1 19335
= 19336 19345
refl 19334
law 19347
subst 19346 372 5 3315 19348
subst 19337 19338 19244 19344 19349
spec 17867 3191 17868
subst 19333 19334 19244 19350 19351
refl 19284
law 19353
subst 19332 19282 19244 19352 19354
subst 19288 19289 19250 19330 19355
spec 19226 19244 19227
subst 19248 19284 19250 19356 19357
subst 19248 19250 19098 19281 19358
* 4166 3101
* 4168 18934
= 19361 17937
= 18934 1
* 4168 5
* 4223 17
= 19365 1
+ 372 163
+ 3206 161
= 19368 1
+ 5 163
+ 17 161
= 19371 25
refl 19370
law 19373
subst 19372 163 3191 6416 19374
+ 1 161
= 19368 19376
refl 19367
law 19378
subst 19377 372 5 3315 19379
subst 19369 19370 19244 19375 19380
spec 17957 5 17958
subst 19366 19367 19244 19381 19382
= 18934 3188
refl 3101
law 19385
subst 19384 276 4168 17452 19386
subst 19363 19364 19244 19383 19387
refl 19360
law 19389
subst 19362 3101 19244 19388 19390
* 1 18934
= 19086 19392
refl 19080
law 19394
subst 19393 183 4166 4213 19395
subst 19088 19360 19245 19391 19396
subst 19088 19245 19098 19359 19397
subst 19088 19098 19089 19243 19398
subst 19088 19089 13643 19095 19399
subst 19087 19080 13643 19400 19395
* 15472 1
= 19402 18960
= 1 19083
= 19083 1
* 500 276
* 19406 13643
* 391 253
* 19408 15472
* 1 15472
= 19409 19410
spec 7460 276 7461
refl 19407
law 19413
subst 19411 19406 13643 19412 19414
= 1 19409
* 19408 1
* 391 264
= 19417 19418
spec 11503 276 11504
spec 19419 13643 19420
subst 19416 19407 19081 19421 19414
subst 19405 19407 18901 19415 19422
refl 19081
law 19424
subst 19404 19081 18901 19423 19425
refl 18902
law 19427
subst 19403 18901 19081 19426 19428
subst 19085 13643 19080 19401 19429
* 18934 1
* 14456 19431
* 19086 6850
= 19432 19433
* 14502 59
* 261 7442
= 19435 19436
all 19437
* 256 17
* 19439 59
* 572 70
= 19440 19441
all 19442
all 19443
spec 763 183 2506
spec 19444 500 19445
spec 19438 3101 19446
spec 19434 18943 19447
subst 19079 19082 18902 19430 19448
refl 18964
law 19450
subst 19078 18964 18902 19449 19451
refl 18958
law 19453
subst 19077 18902 18964 19452 19454
subst 18963 18966 18949 19075 19455
+ 18955 1
= 18956 19457
refl 18954
law 19459
subst 19458 18900 18903 2506 19460
subst 18957 18958 18949 19456 19461
+ 18936 1
* 15473 19463
+ 18955 19053
= 19464 19465
* 18924 8
+ 18925 19059
= 19467 19468
all 19469
spec 74 13644 2506
spec 19470 18944 19471
spec 19466 1 19472
subst 18952 18954 18949 19462 19473
mp 18950 18951 19474
intro 19475
mp 18942 18946 19476
intro 19477
mp 18933 2506 19478
intro 19479
gen 19480
mp 18906 18922 19481
intro 19482
dne 19483
mp 18899 2506 19484
intro 19485
gen 19486
mp 18860 18890 19487
intro 19488
dne 19489
mp 18857 2506 19490
intro 19491
gen 19492
mp 248 2506 19493
intro 19494
dne 19495
intro 19496
intro 19497
intro 19498
intro 19499
gen 19500
gen 19501
gen 19502
gen 19503
mp 801 18847 19504
intro 19505
* 1438 69
= 19507 1
* 127 83
* 127 69
* 142 19510
= 19511 1
* 127 17394
* 161 163
= 1 19514
spec 9489 70 9495
refl 759
law 19517
subst 19515 759 19513 19516 19518
= 19511 1344
= 19510 1
* 17 163
= 1 19522
= 19522 1
= 19522 70
refl 17394
law 19526
subst 19525 70 3188 6004 19527
subst 19524 18790 18657 18811 19528
subst 19523 17394 18657 19529 19527
* 17 64
= 19123 1
* 1 69
= 19132 59
refl 19533
law 19535
subst 19534 69 3298 8853 19536
* 3188 5
spec 9606 5 9607
* 70 5
= 19140 3188
refl 19540
law 19542
subst 19541 70 3188 6004 19543
= 1 19140
spec 9477 5 9617
subst 19545 19540 19531 19546 19543
subst 19532 19540 19538 19544 19547
subst 19532 19538 19533 19539 19548
subst 19532 19533 18657 19537 19549
= 19510 701
refl 83
law 19552
subst 19551 59 64 18439 19553
subst 19521 19531 18657 19550 19554
subst 19521 18657 17394 19530 19555
refl 19509
law 19557
subst 19520 83 17394 19556 19558
subst 19512 19513 759 19519 19559
spec 17783 59 17784
subst 19508 19509 759 19560 19561
gen 19562
gen 19563
gen 19564
gen 19565
mp 764 19506 19566
intro 19567
* 17 18356
s 19569
= 10706 19570
imp 19571 89
all 19572
imp 19573 89
s 59
* 6 19575
= 19576 750
spec 19572 19575 2506
s 64
* 208 19579
* 1 1
* 1 19581
s 19582
= 19580 19583
* 6 5
s 19585
* 404 19586
= 19587 1
+ 19581 19582
+ 19581 19589
+ 19581 19590
+ 1 19591
+ 1 19592
+ 1 19593
+ 51 19594
+ 51 19595
* 208 208
* 208 19597
s 19598
* 6 6
* 6 19600
s 19601
= 1 19602
= 19602 1
+ 19595 51
+ 748 749
+ 748 19606
+ 748 19607
+ 5 19608
+ 5 19609
+ 5 19610
+ 51 19611
+ 19612 51
= 19613 1
+ 19594 51
+ 51 19615
+ 19611 51
+ 51 19617
= 19618 371
= 19617 1
+ 51 19593
+ 1 19621
spec 4522 19593 4524
+ 19593 51
+ 1 19624
+ 19610 51
+ 5 19626
= 19627 8
= 19626 1
+ 51 19592
+ 1 19630
spec 4522 19592 4524
+ 19592 51
+ 1 19633
+ 19609 51
+ 5 19635
= 19636 8
= 19635 1
+ 51 19591
+ 1 19639
spec 4522 19591 4524
+ 19591 51
+ 1 19642
+ 19608 51
+ 5 19644
= 19645 8
= 19644 1
+ 51 19590
+ 19581 19648
+ 748 371
+ 748 1
+ 51 19651
= 19650 19652
+ 18356 8
+ 18356 1
+ 5 19655
= 19654 19656
all 19657
spec 34 19581 2506
spec 19658 51 19659
spec 19653 19590 19660
+ 19590 51
+ 19581 19662
+ 19607 51
+ 748 19664
= 19665 19651
= 19664 1
+ 51 19589
+ 19581 19668
spec 19653 19589 19660
+ 19589 51
+ 19581 19671
+ 19606 51
+ 748 19673
= 19674 19651
= 19673 1
+ 51 19582
+ 19581 19677
spec 19653 19582 19660
+ 19582 51
+ 19581 19680
+ 749 51
+ 748 19682
= 19683 19651
+ 749 1
+ 1 749
= 19685 19686
spec 15 19582 2506
spec 19687 51 19688
refl 19681
law 19690
subst 19684 19680 19677 19689 19691
+ 19606 1
+ 748 19685
= 19693 19694
+ 18356 5
+ 19696 1
= 19697 19654
all 19698
spec 23 19581 2506
spec 19699 19582 19700
spec 19695 51 19701
subst 19676 19681 19678 19692 19702
subst 19676 19678 19668 19679 19703
refl 19672
law 19705
subst 19675 19671 19668 19704 19706
+ 19607 1
+ 748 19693
= 19708 19709
spec 19699 19589 19700
spec 19710 51 19711
subst 19667 19672 19669 19707 19712
subst 19667 19669 19648 19670 19713
refl 19663
law 19715
subst 19666 19662 19648 19714 19716
+ 19608 1
+ 748 19708
= 19718 19719
spec 19699 19590 19700
spec 19720 51 19721
subst 19647 19663 19649 19717 19722
subst 19647 19649 19639 19661 19723
refl 19643
law 19725
subst 19646 19642 19639 19724 19726
+ 19609 1
+ 5 19718
= 19728 19729
spec 22 19591 4535
spec 19730 51 19731
subst 19638 19643 19640 19727 19732
subst 19638 19640 19630 19641 19733
refl 19634
law 19735
subst 19637 19633 19630 19734 19736
+ 19610 1
+ 5 19728
= 19738 19739
spec 22 19592 4535
spec 19740 51 19741
subst 19629 19634 19631 19737 19742
subst 19629 19631 19621 19632 19743
refl 19625
law 19745
subst 19628 19624 19621 19744 19746
+ 19611 1
+ 5 19738
= 19748 19749
spec 22 19593 4535
spec 19750 51 19751
subst 19620 19625 19622 19747 19752
subst 19620 19622 19595 19623 19753
refl 19616
law 19755
subst 19619 19615 19595 19754 19756
+ 19612 1
+ 51 19748
= 19758 19759
spec 5234 19594 5235
spec 19760 51 19761
subst 19614 19616 19596 19757 19762
s 19595
= 1 19613
+ 19595 0
s 19766
+ 19612 0
s 19768
= 19769 208
add0 19595
law 19771
refl 19767
law 19773
subst 19770 19766 19595 19772 19774
addS 19595 0
law 19776
subst 19614 19767 19764 19775 19777
refl 19605
law 19779
subst 19765 19605 19764 19778 19780
= 19602 208
= 19601 1
+ 1 19581
+ 1 19784
+ 51 19785
* 371 19786
+ 5 748
+ 5 19788
+ 51 19789
* 3199 19790
= 19791 1
+ 1 19590
+ 19786 19793
+ 5 19607
+ 19790 19795
= 19796 1
+ 19785 19793
+ 51 19798
+ 19789 19795
+ 51 19800
= 19801 371
= 19800 1
+ 19784 19793
+ 1 19804
+ 19788 19795
+ 5 19806
= 19807 8
= 19806 1
+ 19581 19793
+ 1 19810
+ 748 19795
+ 5 19812
= 19813 8
+ 748 8
+ 5 19651
= 19815 19816
spec 19658 1 19659
spec 19817 19590 19818
refl 19811
law 19820
subst 19814 19810 19592 19819 19821
+ 19788 1
= 19823 19816
spec 22 19581 4535
spec 19824 19793 19825
subst 19809 19811 19593 19822 19826
refl 19805
law 19828
subst 19808 19804 19593 19827 19829
+ 19789 1
+ 5 19823
= 19831 19832
spec 22 19784 4535
spec 19833 19793 19834
subst 19803 19805 19594 19830 19835
refl 19799
law 19837
subst 19802 19798 19594 19836 19838
+ 19790 1
+ 51 19831
= 19840 19841
spec 5234 19785 5235
spec 19842 19793 19843
subst 19797 19799 19595 19839 19844
* 51 19786
* 1 19786
+ 19846 19847
* 51 19790
* 5 19790
+ 19849 19850
= 19851 1
+ 19786 19847
+ 19790 19850
= 19854 19840
= 19850 1
* 1 19785
+ 52 19857
* 5 19789
+ 5251 19859
= 19860 1
+ 1 19857
+ 5 19859
= 19863 8
= 19859 1
* 1 19784
+ 19581 19866
* 5 19788
+ 748 19868
= 19869 19651
* 5 8
+ 748 59
= 19871 19872
spec 73 1 5261
spec 19873 19581 19874
refl 19867
law 19876
subst 19870 19866 19589 19875 19877
spec 19873 19784 19874
subst 19865 19867 19590 19878 19879
refl 19862
law 19881
subst 19864 19857 19590 19880 19882
+ 1 19859
= 19860 19884
refl 19858
law 19886
subst 19885 52 1 5254 19887
subst 19861 19862 19793 19883 19888
spec 5260 19785 5262
subst 19856 19858 19793 19889 19890
refl 19853
law 19892
subst 19855 19847 19793 19891 19893
+ 1 19850
= 19851 19895
= 19849 1
* 51 19785
+ 5271 19898
* 51 19789
+ 5271 19900
= 19901 1
+ 51 19898
+ 51 19900
= 19904 371
= 19900 1
* 51 19784
+ 55 19907
* 51 19788
+ 372 19909
= 19910 1
+ 1 19907
+ 5 19909
= 19913 8
= 19909 1
* 51 19581
+ 55 19916
* 51 748
+ 372 19918
= 19919 1
+ 1 19916
+ 5 19918
= 19922 8
spec 56 19581 2506
refl 19921
law 19925
subst 19923 19916 19581 19924 19926
+ 1 19918
= 19919 19928
refl 19917
law 19930
subst 19929 55 1 17031 19931
subst 19920 19921 19784 19927 19932
spec 5294 1 5295
spec 5293 19581 19934
subst 19915 19917 19784 19933 19935
refl 19912
law 19937
subst 19914 19907 19784 19936 19938
+ 1 19909
= 19910 19940
refl 19908
law 19942
subst 19941 55 1 17031 19943
subst 19911 19912 19785 19939 19944
spec 5293 19784 19934
subst 19906 19908 19785 19945 19946
refl 19903
law 19948
subst 19905 19898 19785 19947 19949
+ 1 19900
= 19901 19951
refl 19899
law 19953
subst 19952 5271 51 5283 19954
subst 19902 19903 19786 19950 19955
spec 5290 19785 5296
subst 19897 19899 19786 19956 19957
refl 19848
law 19959
subst 19896 19846 19786 19958 19960
subst 19852 19853 19794 19894 19961
spec 3218 19786 3221
subst 19792 19848 19794 19962 19963
subst 19792 19794 19595 19845 19964
* 371 19597
* 3199 19600
= 19967 3216
= 19600 1
* 371 371
* 3199 3199
= 19971 1
+ 371 19784
spec 5233 19784 6381
* 1 371
+ 5288 19975
* 5 3199
+ 5239 19977
= 19978 1
+ 371 19975
+ 3199 19977
= 19981 5232
= 19977 1
+ 52 19581
+ 5251 748
+ 1 748
= 19985 19986
refl 19984
law 19988
subst 19987 52 1 5254 19989
spec 5260 1 5262
subst 19983 19984 19784 19990 19991
refl 19980
law 19993
subst 19982 19975 19784 19992 19994
+ 1 19977
= 19978 19996
= 5239 1
= 5272 1
+ 51 55
= 5275 371
refl 20000
law 20002
subst 20001 55 1 17031 20003
+ 1 372
= 5272 20005
refl 5289
law 20007
subst 20006 5271 51 5283 20008
subst 19999 20000 371 20004 20009
spec 5290 1 5296
subst 19998 5289 371 20010 20011
refl 19976
law 20013
subst 19997 5288 371 20012 20014
subst 19979 19980 19973 19995 20015
spec 3218 371 3221
subst 19972 19976 19973 20016 20017
subst 19972 19973 19786 19974 20018
* 371 208
* 3199 6
= 20021 3216
refl 20020
law 20023
subst 20022 208 371 3250 20024
* 1 6
= 19600 20026
refl 19597
law 20028
subst 20027 208 371 3250 20029
subst 19969 20020 19970 20025 20030
subst 19969 19970 19786 20019 20031
refl 19966
law 20033
subst 19968 19597 19786 20032 20034
* 1 19600
= 19601 20036
refl 19598
law 20038
subst 20037 208 371 3250 20039
subst 19783 19966 19787 20035 20040
subst 19783 19787 19595 19965 20041
refl 19599
law 20043
subst 19782 19598 19595 20042 20044
subst 19604 19764 19605 19781 20045
subst 19604 19605 19596 19763 20046
subst 19603 19599 19596 20047 20044
+ 51 19784
* 6328 20049
+ 51 19788
* 6330 20051
= 20052 1
+ 1 19793
+ 51 20054
+ 20049 20055
+ 5 19795
+ 51 20057
+ 20051 20058
= 20059 1
+ 19784 20055
+ 51 20061
+ 19788 20058
+ 51 20063
= 20064 371
= 20063 1
+ 19581 20055
+ 1 20067
+ 748 20058
+ 5 20069
= 20070 8
= 20069 1
+ 19581 20054
+ 51 20073
+ 748 20057
+ 51 20075
= 20076 371
= 20075 1
spec 19817 19793 19818
subst 20078 19811 19593 19822 20079
refl 20074
law 20081
subst 20077 20073 19593 20080 20082
spec 19653 20054 19660
subst 20072 20074 19621 20083 20084
refl 20068
law 20086
subst 20071 20067 19621 20085 20087
spec 19824 20055 19825
subst 20066 20068 19622 20088 20089
subst 20066 19622 19595 19623 20090
refl 20062
law 20092
subst 20065 20061 19595 20091 20093
+ 20051 1
+ 51 19823
= 20095 20096
spec 5234 19784 5235
spec 20097 20055 20098
subst 20060 20062 19596 20094 20099
* 51 20049
* 371 20049
+ 20101 20102
* 51 20051
* 3199 20051
+ 20104 20105
= 20106 1
+ 20049 20102
+ 20051 20105
= 20109 20095
= 20105 1
+ 1 19589
+ 20049 20112
+ 5 19606
+ 20051 20114
= 20115 1
+ 19784 20112
+ 51 20117
+ 19788 20114
+ 51 20119
= 20120 371
= 20119 1
+ 19581 20112
+ 1 20123
+ 748 20114
+ 5 20125
= 20126 8
spec 19817 19589 19818
refl 20124
law 20129
subst 20127 20123 19793 20128 20130
spec 19824 20112 19825
subst 20122 20124 20054 20131 20132
refl 20118
law 20134
subst 20121 20117 20054 20133 20135
spec 20097 20112 20098
subst 20116 20118 20055 20136 20137
* 1 20049
+ 20101 20139
* 5 20051
+ 20104 20141
= 20142 1
+ 20049 20139
+ 20051 20141
= 20145 20095
= 20141 1
+ 52 19866
+ 5251 19868
= 20149 1
+ 1 19866
+ 5 19868
= 20152 8
refl 20151
law 20154
subst 20153 19866 19589 19875 20155
+ 1 19868
= 20149 20157
refl 20148
law 20159
subst 20158 52 1 5254 20160
subst 20150 20151 20112 20156 20161
spec 5260 19784 5262
subst 20147 20148 20112 20162 20163
refl 20144
law 20165
subst 20146 20139 20112 20164 20166
+ 1 20141
= 20142 20168
= 20104 1
+ 5271 19907
+ 5271 19909
= 20172 1
+ 51 19907
+ 51 19909
= 20175 371
refl 20174
law 20177
subst 20176 19907 19784 19936 20178
= 20172 19940
refl 20171
law 20181
subst 20180 5271 51 5283 20182
subst 20173 20174 20049 20179 20183
spec 5290 19784 5296
subst 20170 20171 20049 20184 20185
refl 20140
law 20187
subst 20169 20101 20049 20186 20188
subst 20143 20144 20113 20167 20189
spec 3218 20049 3221
subst 20111 20140 20113 20190 20191
subst 20111 20113 20055 20138 20192
refl 20108
law 20194
subst 20110 20102 20055 20193 20195
+ 1 20105
= 20106 20197
refl 20103
law 20199
subst 20198 20101 20049 20186 20200
subst 20107 20108 20056 20196 20201
* 6330 1
+ 55 3216
= 20203 20204
spec 3219 371 3220
spec 20205 20049 20206
subst 20053 20103 20056 20202 20207
subst 20053 20056 19596 20100 20208
* 208 1
s 20210
* 6328 20211
* 6330 19586
= 20213 20203
= 19586 1
+ 19784 51
+ 19788 51
= 20217 1
+ 51 19581
+ 1 20219
spec 4522 19581 4524
+ 19581 51
+ 1 20222
+ 748 51
+ 5 20224
= 20225 8
= 19651 19986
spec 15 19581 2506
spec 20227 51 20228
refl 20223
law 20230
subst 20226 20222 20219 20229 20231
spec 19824 51 19825
subst 20218 20223 20220 20232 20233
subst 20218 20220 20049 20221 20234
s 19784
= 1 20217
+ 19784 0
s 20238
+ 19788 0
s 20240
= 20241 208
add0 19784
law 20243
refl 20239
law 20245
subst 20242 20238 19784 20244 20246
addS 19784 0
law 20248
subst 20218 20239 20236 20247 20249
refl 20216
law 20251
subst 20237 20216 20236 20250 20252
= 19586 208
= 19585 1
* 371 1
* 3199 5
= 20257 1
+ 55 19581
+ 372 748
= 20260 19986
refl 20259
law 20262
subst 20261 55 1 17031 20263
spec 3218 1 3221
subst 20258 20259 19784 20264 20265
= 19585 64
refl 20210
law 20268
subst 20267 208 371 3250 20269
subst 20255 20256 19784 20266 20270
refl 20211
law 20272
subst 20254 20210 19784 20271 20273
subst 20215 20236 20216 20253 20274
subst 20215 20216 20049 20235 20275
refl 20212
law 20277
subst 20214 20211 20049 20276 20278
* 1 19586
= 19587 20280
* 6318 20211
refl 20282
law 20283
subst 20281 6318 6328 6407 20284
subst 19588 20212 20050 20279 20285
subst 19588 20050 19596 20209 20286
subst 19588 19596 19599 20048 20287
subst 19584 208 5 12803 20288
mp 19577 19578 20289
intro 20290
mp 19574 2506 20291
intro 20292
gen 20293
mp 211 12796 20294
intro 20295
dne 20296
intro 20297
gen 20298
mp 756 19568 20299
intro 20300
spec 213 1 2506
mp 207 20302 10967
intro 20303
gen 20304
mp 747 20301 20305
intro 20306
= 8 276
imp 20308 89
all 20309
imp 20310 89
imp 20311 731
imp 692 20312
all 20313
imp 20314 735
imp 20315 89
imp 20316 89
imp 692 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 743 20322
all 20323
imp 1194 731
imp 692 20325
all 20326
imp 20327 215
imp 20328 89
imp 20329 89
imp 692 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
ind 743
= 59 183
imp 20337 89
all 20338
imp 20339 89
imp 1194 20340
imp 692 20341
all 20342
imp 117 89
imp 20343 20344
imp 20345 89
imp 20346 89
imp 475 20347
imp 20348 89
spec 20333 208 2506
mp 475 2506 18862
= 371 0
imp 20352 89
all 20353
imp 20354 89
spec 196 0 2506
spec 5051 1 5052
spec 5050 0 20357
mp 692 20358 2506
mp 1194 20359 2506
mp 20355 20356 20360
intro 20361
dne 20362
intro 20363
intro 20364
gen 20365
mp 20343 2506 20366
mp 117 20367 6931
intro 20368
mp 20346 20351 20369
intro 20370
mp 20349 20350 20371
intro 20372
mp 20335 20336 20373
= 8 253
imp 20375 89
all 20376
imp 20377 89
imp 20378 731
imp 692 20379
all 20380
imp 936 89
imp 20381 20382
imp 20383 89
imp 20384 89
imp 692 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
* 5 183
= 371 20391
imp 20392 89
all 20393
imp 20394 89
* 17 276
= 59 20396
imp 20397 89
all 20398
imp 20399 89
imp 20311 20400
imp 692 20401
all 20402
= 128 20391
imp 20404 89
all 20405
imp 20406 89
imp 20407 89
imp 20403 20408
imp 20409 89
imp 20410 89
imp 20395 20411
imp 20412 89
spec 20388 20026 2506
spec 699 1 2506
spec 698 6 20415
mp 692 20416 2506
spec 475 5 2506
mp 10986 20417 20418
mp 20395 2506 20419
imp 8142 89
spec 8991 183 8993
imp 772 399
imp 692 20423
spec 20424 1 2506
mp 692 20425 2506
spec 714 17 9778
spec 224 183 18238
mp 20311 20428 2506
mp 20421 20429 2506
mp 293 20427 20430
mp 727 20426 20431
mp 731 20422 20432
mp 20400 2506 20433
intro 20434
= 64 20391
spec 20398 5 2506
= 3188 20396
subst 1153 1 183 2506 10964
* 1 276
= 281 20440
spec 66 183 2506
spec 20441 5 20442
subst 20438 183 1 20439 20443
mp 20436 20437 20444
intro 20445
mp 20400 2506 20446
intro 20447
mp 20421 20435 20448
intro 20449
dne 20450
intro 20451
intro 20452
gen 20453
mp 20403 2506 20454
= 8 20391
imp 20456 89
all 20457
imp 20458 89
spec 6979 1 6980
spec 16004 20026 20460
mp 136 20461 2506
spec 722 1 2506
spec 721 6 20463
mp 10986 20464 20418
mp 20459 20462 20465
mp 20407 20455 20466
intro 20467
mp 20410 20420 20468
intro 20469
mp 20413 20414 20470
intro 20471
intro 20472
mp 136 2506 2506
intro 20474
intro 20475
mp 736 2506 20476
intro 20477
dne 20478
mp 136 20473 20479
intro 20480
mp 734 2506 2506
intro 20482
intro 20483
mp 736 2506 20484
intro 20485
dne 20486
mp 734 20481 20487
intro 20488
mp 737 2506 2506
intro 20490
intro 20491
mp 739 2506 20492
intro 20493
dne 20494
mp 737 20489 20495
intro 20496
mp 739 2506 15167
intro 20498
dne 20499
mp 692 20497 20500
intro 20501
mp 740 20502 2506
mp 20390 2506 20503
intro 20504
gen 20505
mp 742 2506 20506
intro 20507
dne 20508
intro 20509
gen 20510
mp 20324 20374 20511
gen 20512
mp 745 20307 20513
intro 20514
+ 9006 1
= 20516 69
imp 20517 89
all 20518
imp 20519 89
= 25 9006
imp 20521 89
all 20522
imp 20523 89
= 128 17291
imp 20525 89
all 20526
imp 20527 89
+ 17291 1
= 20529 5
imp 20530 89
all 20531
imp 20532 89
imp 20533 136
imp 20528 20534
spec 16005 5251 16006
spec 20535 59 20536
= 5 5251
imp 1454 136
spec 125 5 2506
spec 20539 5251 20540
= 1 9006
refl 5251
law 20543
subst 20542 5251 5 16546 20544
mp 20538 20541 20545
mp 20524 20537 20546
= 20529 163
imp 20548 89
all 20549
imp 20550 89
imp 692 20551
imp 9662 20552
= 162 1342
imp 20554 89
all 20555
imp 20556 89
imp 123 20557
imp 16053 20558
all 20559
= 10228 163
imp 20561 89
all 20562
imp 20563 89
imp 123 20564
imp 10678 20565
all 20566
all 20567
spec 172 5 2506
spec 20568 5 20569
spec 20560 51 20570
spec 20553 1 20571
mp 9658 20572 9684
mp 692 20573 2506
mp 20520 20547 20574
intro 20575
gen 20576
gen 20577
mp 723 20515 20578
intro 20579
+ 4196 1
= 20581 3231
imp 20582 89
all 20583
imp 20584 89
= 4248 18
imp 20586 89
all 20587
imp 20588 89
imp 20589 16002
all 20590
spec 181 5 2506
spec 20591 1 20592
spec 179 51 20593
= 184 3231
imp 20595 89
all 20596
imp 20597 89
= 20581 183
imp 20599 89
all 20600
imp 20601 89
+ 4198 1
= 20603 276
imp 20604 89
all 20605
imp 20606 89
= 20603 5
imp 20608 89
all 20609
imp 20610 89
imp 6922 20611
imp 20607 20612
+ 4235 1
= 20614 17
imp 20615 89
all 20616
imp 20617 89
= 20614 5
imp 20619 89
all 20620
imp 20621 89
imp 123 20622
imp 20618 20623
all 20624
spec 140 3231 2506
spec 20625 6 20626
spec 20613 3228 20627
= 3231 6
imp 5312 20611
spec 125 3231 2506
spec 20630 6 20631
refl 6
law 20633
subst 8142 6 3199 5323 20634
subst 5312 3199 6 20635 5310
mp 20629 20632 20636
mp 20602 20628 20637
= 7 3231
imp 20639 89
all 20640
imp 20641 89
imp 201 6922
imp 10691 20643
spec 15252 208 15253
spec 20644 3228 20645
mp 188 20646 2506
= 208 3228
spec 5794 3228 5795
subst 3232 3228 371 3230 3248
subst 3227 371 3228 20650 3250
mp 20648 20649 20651
mp 20642 20647 20652
mp 20598 20638 20653
mp 20585 20594 20654
intro 20655
gen 20656
gen 20657
mp 716 20580 20658
intro 20659
= 1344 757
imp 20661 89
all 20662
imp 20663 89
* 127 64
= 20665 69
spec 20662 64 2506
* 142 3298
= 20668 1
* 701 5
* 1342 17
= 20671 3188
refl 20670
law 20673
subst 20672 701 17 2506 20674
= 1 20671
spec 9589 5 9590
subst 20676 20670 20665 20677 20674
subst 20669 20670 69 20675 20678
mp 20666 20667 20679
intro 20680
mp 20664 2506 20681
intro 20682
gen 20683
mp 704 2506 20684
intro 20685
dne 20686
intro 20687
gen 20688
gen 20689
gen 20690
mp 713 20660 20691
intro 20692
+ 5271 1
= 20694 69
imp 20695 89
all 20696
imp 20697 89
= 371 5271
imp 20699 89
all 20700
imp 20701 89
= 20694 5
imp 20703 89
all 20704
imp 20705 89
imp 20706 692
imp 20702 20707
spec 5051 5271 5052
spec 20708 59 20709
= 51 5271
imp 8259 692
spec 125 51 2506
spec 20712 5271 20713
= 1 5271
refl 5271
law 20716
subst 20715 5271 51 5283 20717
mp 20711 20714 20718
mp 20702 20710 20719
= 20694 163
imp 20721 89
all 20722
imp 20723 89
imp 692 20724
imp 874 20725
= 16064 1342
imp 20727 89
all 20728
imp 20729 89
imp 123 20730
imp 768 20731
all 20732
spec 16079 5 16080
spec 20733 51 20734
spec 20726 1 20735
mp 688 20736 2506
mp 692 20737 2506
mp 20698 20720 20738
intro 20739
intro 20740
gen 20741
gen 20742
mp 700 20693 20743
intro 20744
= 0 379
imp 20746 89
all 20747
imp 20748 89
imp 20749 89
imp 377 20750
imp 20751 89
= 0 414
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
imp 412 20757
imp 20758 89
imp 1826 20759
imp 1826 89
= 0 428
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
imp 427 20766
imp 20767 89
imp 20761 20768
imp 20769 89
imp 20760 20770
imp 20771 89
imp 15229 20772
imp 390 20773
all 20774
all 20775
imp 20752 89
imp 20776 20777
imp 20778 89
imp 20779 89
imp 20752 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
spec 681 0 2506
* 51 0
s 20787
= 371 20788
imp 20789 89
all 20790
imp 20791 89
* 1 20788
+ 20793 0
= 0 20794
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
imp 20792 20799
imp 20800 89
* 183 0
s 20802
= 7 20803
imp 20804 89
all 20805
imp 20806 89
* 1 20803
+ 20808 5
= 0 20809
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
imp 20807 20814
imp 20815 89
* 406 0
s 20817
= 405 20818
imp 20819 89
all 20820
imp 20821 89
* 1 20818
+ 20823 6
= 0 20824
imp 20825 89
all 20826
imp 20827 89
imp 20828 89
imp 20822 20829
imp 20830 89
imp 1072 20831
= 7 20818
imp 20833 89
all 20834
imp 20835 89
+ 20823 5
= 0 20837
imp 20838 89
all 20839
imp 20840 89
imp 20841 89
imp 20836 20842
imp 20843 89
imp 1073 20844
imp 20845 89
imp 20832 20846
imp 20847 89
imp 20816 20848
imp 390 20849
all 20850
all 20851
imp 20801 89
imp 20852 20853
imp 20854 89
imp 20855 89
imp 20801 20856
imp 20857 89
spec 20783 0 2506
+ 51 0
= 20860 20788
spec 20790 0 2506
= 20860 1
= 1 20788
= 20788 208
mul0 51
law 20866
refl 20788
law 20868
subst 20865 20787 0 20867 20869
subst 20864 20788 51 20870 20869
add0 51
law 20872
subst 20863 51 20788 20871 20873
mp 20861 20862 20874
intro 20875
mp 20792 2506 20876
* 0 20788
+ 20878 0
= 0 20879
spec 20796 0 2506
= 1 20879
= 20879 1
+ 0 0
add0 0
law 20885
= 20879 3234
= 20878 1
* 0 51
spec 49 51 2506
= 20878 48
refl 20878
law 20892
subst 20891 20788 51 20870 20893
subst 20888 20889 0 20890 20894
refl 20879
law 20896
subst 20887 20878 0 20895 20897
subst 20883 20884 0 20886 20898
subst 20882 20879 0 20899 20897
mp 20880 20881 20900
intro 20901
mp 20798 20877 20902
intro 20903
mp 20801 2506 20904
mp 20852 2506 15265
mp 20801 20906 20904
intro 20907
mp 20855 20905 20908
intro 20909
mp 20858 20859 20910
intro 20911
mp 20785 20786 20912
intro 20913
gen 20914
mp 684 20745 20915
intro 20916
imp 1150 119
imp 13138 20918
all 20919
all 20920
imp 653 20921
all 20922
imp 3137 3702
imp 20924 89
imp 20925 89
imp 386 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 3148 119
imp 20934 20935
all 20936
all 20937
ind 653
imp 3683 206
spec 470 17 2506
spec 20940 1 20941
mp 3148 20942 2506
subst 1153 1 0 20943 10964
spec 20940 5 20941
mp 20934 20945 2506
subst 1454 0 1 20944 20946
intro 20947
intro 20948
gen 20949
gen 20950
mp 20938 20939 20951
imp 13076 7173
imp 13141 1454
imp 20954 89
imp 20953 20955
imp 20956 89
imp 20957 89
imp 5531 20958
imp 20959 89
imp 20960 89
all 20961
imp 7127 209
imp 7128 119
imp 20964 89
imp 20963 20965
imp 20966 89
imp 20967 89
imp 7900 20968
imp 20969 89
imp 20970 89
all 20971
imp 20972 89
imp 2073 20973
imp 510 607
all 20975
imp 20976 209
imp 20976 89
imp 20978 119
imp 20979 89
imp 20977 20980
imp 20981 89
imp 20982 89
imp 6680 20983
imp 20984 89
imp 20985 89
all 20986
imp 20987 89
imp 13154 20988
all 20989
spec 624 127 2506
spec 20990 17 20991
spec 20974 5 20992
mp 13138 20993 2506
imp 8334 89
imp 20995 89
imp 7900 20996
imp 20997 89
imp 20998 89
all 20999
imp 7505 209
imp 7506 119
imp 21002 89
imp 21001 21003
imp 21004 89
imp 21005 89
imp 7503 21006
imp 21007 89
imp 21008 89
all 21009
imp 21010 89
imp 5166 21011
imp 4076 587
imp 21013 89
imp 21014 89
imp 386 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
imp 4103 209
imp 4105 119
imp 21025 89
imp 21024 21026
imp 21027 89
imp 21028 89
imp 21023 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 4400 21034
all 21035
spec 624 142 2506
spec 21036 127 21037
spec 21012 5 21038
mp 13025 21039 2506
= 127 17
mp 8334 2506 8461
intro 21042
dne 21043
mp 7128 21044 2506
subst 1222 17 1 21045 5066
imp 7101 4001
imp 21047 89
imp 21048 89
imp 386 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
imp 21054 89
all 21055
imp 21056 89
= 7181 7214
imp 21058 89
all 21059
imp 21060 89
+ 7219 255
= 17 21062
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
imp 21061 21067
imp 21068 89
imp 21069 89
imp 7479 21070
imp 21071 89
imp 21072 89
imp 386 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 7503 1454
imp 21081 21082
imp 8738 119
imp 8374 21084
all 21085
spec 21086 5 2506
spec 21083 1 21087
mp 21057 21088 2506
mp 7900 21089 2506
subst 1454 1 17 21046 21090
imp 7127 8027
imp 7128 1453
imp 21093 89
imp 21092 21094
mp 21093 2506 2506
intro 21096
intro 21097
mp 21095 2506 21098
intro 21099
dne 21100
mp 7128 21101 2506
subst 12430 5 17 21091 21102
mp 21041 2506 21103
intro 21104
mp 8334 2506 8561
intro 21106
dne 21107
mp 7127 21108 2506
subst 1222 17 208 21109 5066
= 183 208
subst 21111 5 1 21090 20634
subst 5309 208 17 21110 21112
mp 21092 2506 2506
intro 21114
intro 21115
mp 21095 2506 21116
intro 21117
dne 21118
mp 7127 21119 2506
subst 12430 6 17 21113 21120
mp 21041 2506 21121
intro 21122
mp 7128 21105 21123
intro 21124
dne 21125
intro 21126
mp 20995 2506 2506
intro 21128
intro 21129
mp 20997 2506 21130
intro 21131
dne 21132
mp 20995 21127 21133
intro 21134
mp 7900 2506 2506
intro 21136
intro 21137
mp 20997 2506 21138
intro 21139
dne 21140
mp 7900 21135 21141
intro 21142
mp 20998 21143 2506
mp 21041 2506 21144
intro 21145
gen 21146
mp 21000 21040 21147
intro 21148
dne 21149
intro 21150
mp 20957 2506 2506
intro 21152
intro 21153
mp 20959 2506 21154
intro 21155
dne 21156
mp 20957 21151 21157
intro 21158
mp 5531 2506 2506
intro 21160
intro 21161
mp 20959 2506 21162
intro 21163
dne 21164
mp 5531 21159 21165
intro 21166
mp 20960 21167 2506
mp 37 2506 21168
intro 21169
gen 21170
mp 20962 20994 21171
intro 21172
dne 21173
intro 21174
intro 21175
gen 21176
gen 21177
intro 21178
gen 21179
mp 20923 20952 21180
gen 21181
mp 655 20917 21182
intro 21183
imp 20962 89
imp 7127 5030
imp 7128 10421
imp 21187 89
imp 21186 21188
imp 21189 89
imp 21190 89
imp 7900 21191
imp 21192 89
imp 21193 89
all 21194
imp 21195 89
s 19439
= 7 21197
imp 21198 89
all 21199
imp 21200 89
* 1 21197
+ 21202 5
= 127 21203
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
imp 21201 21208
imp 21209 89
imp 21210 89
all 21211
imp 13455 89
all 21213
imp 21214 89
all 21215
spec 498 5 2506
spec 21216 1 21217
spec 496 127 21218
imp 7505 9430
imp 7506 12430
imp 21221 89
imp 21220 21222
imp 21223 89
imp 21224 89
imp 7503 21225
imp 21226 89
imp 21227 89
all 21228
imp 21229 89
spec 21228 1 2506
= 142 379
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
imp 377 21236
imp 21237 89
= 500 315
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
imp 313 21243
imp 21244 89
= 500 414
imp 21246 89
all 21247
imp 21248 89
imp 21249 89
imp 412 21250
imp 21251 89
imp 1881 21252
= 500 428
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
imp 427 21258
imp 21259 89
imp 1883 21260
imp 21261 89
imp 21253 21262
imp 21263 89
imp 21245 21264
imp 1830 21265
all 21266
all 21267
= 184 1850
imp 21269 89
all 21270
imp 21271 89
+ 1855 17
= 142 21273
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
imp 21272 21278
imp 21279 89
imp 21280 89
imp 21268 21281
imp 21282 89
imp 21283 89
imp 21238 21284
imp 21285 89
imp 21286 89
all 21287
imp 21288 89
spec 7898 17 2506
= 371 13534
imp 21291 89
all 21292
imp 21293 89
+ 13539 0
= 127 21295
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
imp 21294 21300
imp 21301 89
* 406 142
s 21303
= 405 21304
imp 21305 89
all 21306
imp 21307 89
* 1 21304
+ 21309 6
= 255 21310
imp 21311 89
all 21312
imp 21313 89
imp 21314 89
imp 21308 21315
imp 21316 89
imp 561 21317
= 7 21304
imp 21319 89
all 21320
imp 21321 89
+ 21309 5
= 255 21323
imp 21324 89
all 21325
imp 21326 89
imp 21327 89
imp 21322 21328
imp 21329 89
imp 563 21330
imp 21331 89
imp 21318 21332
imp 21333 89
imp 1045 21334
imp 554 21335
all 21336
all 21337
imp 21338 21211
imp 21339 89
imp 21340 89
imp 21302 21341
imp 21342 89
spec 21287 5 2506
mp 21302 2506 2506
= 444 1934
imp 21346 89
all 21347
imp 21348 89
* 1079 255
s 21350
= 405 21351
imp 21352 89
all 21353
imp 21354 89
* 1 21351
+ 21356 6
= 500 21357
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 21355 21362
imp 21363 89
imp 8442 21364
= 7 21351
imp 21366 89
all 21367
imp 21368 89
+ 21356 5
= 500 21370
imp 21371 89
all 21372
imp 21373 89
imp 21374 89
imp 21369 21375
imp 21376 89
imp 8444 21377
imp 21378 89
imp 21365 21379
imp 21380 89
imp 14541 21381
imp 21349 21382
* 406 500
s 21384
= 405 21385
imp 21386 89
all 21387
imp 21388 89
* 1 21385
+ 21390 6
= 391 21391
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
imp 21389 21396
imp 21397 89
imp 2469 21398
= 7 21385
imp 21400 89
all 21401
imp 21402 89
+ 21390 5
= 391 21404
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
imp 21403 21409
imp 21410 89
imp 2471 21411
imp 21412 89
imp 21399 21413
imp 21414 89
imp 903 21415
imp 4017 21416
all 21417
spec 21418 5 2506
spec 21383 1 21419
= 12067 1115
imp 21421 89
all 21422
imp 21423 89
imp 14779 6922
imp 10472 21425
spec 15252 500 15253
spec 21426 501 21427
mp 554 21428 2506
spec 117 500 2506
mp 21424 21429 21430
mp 1119 21420 21431
mp 1045 21432 2506
intro 21433
intro 21434
gen 21435
gen 21436
mp 21338 2506 21437
mp 21210 21438 2506
intro 21439
mp 21340 21345 21440
intro 21441
mp 21343 21344 21442
intro 21443
mp 21289 21290 21444
intro 21445
mp 7900 2506 21446
* 1123 17
s 21448
= 405 21449
imp 21450 89
all 21451
imp 21452 89
* 1 21449
+ 21454 6
= 127 21455
imp 21456 89
all 21457
imp 21458 89
imp 21459 89
imp 21453 21460
imp 21461 89
= 254 21449
imp 21463 89
all 21464
imp 21465 89
+ 21454 142
= 127 21467
imp 21468 89
all 21469
imp 21470 89
imp 21471 89
imp 21466 21472
imp 21473 89
* 1942 127
s 21475
= 7181 21476
imp 21477 89
all 21478
imp 21479 89
* 1 21476
+ 21481 255
= 142 21482
imp 21483 89
all 21484
imp 21485 89
imp 21486 89
imp 21480 21487
imp 21488 89
= 7 21476
imp 21490 89
all 21491
imp 21492 89
+ 21481 5
= 142 21494
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
imp 21493 21499
imp 21500 89
imp 21501 12430
imp 21489 21502
* 4021 142
s 21504
= 184 21505
imp 21506 89
all 21507
imp 21508 89
* 1 21505
+ 21510 17
= 255 21511
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
imp 21509 21516
imp 21517 89
= 7 21505
imp 21519 89
all 21520
imp 21521 89
+ 21510 5
= 255 21523
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
imp 21522 21528
imp 21529 89
imp 21530 119
imp 21518 21531
all 21532
imp 14541 119
imp 14529 21534
all 21535
all 21536
= 391 344
imp 21538 89
all 21539
imp 21540 89
imp 21541 89
imp 342 21542
imp 21543 89
= 391 356
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
imp 355 21549
imp 21550 89
imp 21551 119
imp 21544 21552
all 21553
all 21554
all 21555
spec 369 17 2506
spec 21556 5 21557
spec 21537 253 21558
spec 21533 127 21559
spec 21503 208 21560
mp 21474 21561 2506
imp 7127 21462
= 7 21449
imp 21564 89
all 21565
imp 21566 89
+ 21454 5
= 127 21568
imp 21569 89
all 21570
imp 21571 89
imp 21572 89
imp 21567 21573
imp 21574 89
imp 7128 21575
imp 21576 89
imp 21563 21577
= 7181 256
imp 21579 89
all 21580
imp 21581 89
= 8035 501
imp 21583 89
all 21584
imp 21585 89
* 501 127
s 21587
= 7 21588
imp 21589 89
all 21590
imp 21591 89
* 1 21588
+ 21593 5
= 142 21594
imp 21595 89
all 21596
imp 21597 89
imp 21598 89
imp 21592 21599
imp 21600 89
= 405 21476
imp 21602 89
all 21603
imp 21604 89
+ 21481 6
= 142 21606
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
imp 21605 21611
imp 21612 89
imp 7505 21613
imp 7506 21501
imp 21615 89
imp 21614 21616
imp 21617 89
imp 21601 21618
imp 21586 21619
imp 1119 21335
all 21621
spec 21622 142 2506
spec 21620 1 21623
spec 107 253 2506
mp 21582 21624 21625
mp 21210 21626 2506
mp 21563 2506 2506
intro 21628
intro 21629
mp 21578 21627 21630
intro 21631
dne 21632
mp 7127 21633 2506
mp 21462 21562 21634
intro 21635
mp 21186 2506 21636
spec 21503 1 21560
mp 21474 21638 2506
mp 21576 2506 2506
intro 21640
intro 21641
mp 21578 21627 21642
intro 21643
dne 21644
mp 7128 21645 2506
mp 21575 21639 21646
intro 21647
mp 21187 21637 21648
intro 21649
mp 21190 21447 21650
intro 21651
mp 21193 21231 21652
intro 21653
mp 21230 2506 21654
intro 21655
gen 21656
mp 21212 21219 21657
intro 21658
dne 21659
intro 21660
mp 538 2506 2506
intro 21662
intro 21663
mp 540 2506 21664
intro 21665
dne 21666
mp 538 21661 21667
intro 21668
mp 522 2506 2506
intro 21670
intro 21671
mp 540 2506 21672
intro 21673
dne 21674
mp 522 21669 21675
intro 21676
mp 541 2506 2506
intro 21678
intro 21679
mp 543 2506 21680
intro 21681
dne 21682
mp 541 21677 21683
intro 21684
mp 543 2506 14275
intro 21686
dne 21687
mp 386 21685 21688
intro 21689
mp 544 21690 2506
mp 21196 2506 21691
intro 21692
gen 21693
mp 546 2506 21694
intro 21695
dne 21696
mp 21185 2506 21697
intro 21698
gen 21699
mp 549 2506 21700
intro 21701
dne 21702
intro 21703
gen 21704
gen 21705
gen 21706
mp 625 21184 21707
intro 21708
imp 331 89
all 21710
+ 851 5
= 21712 17
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
imp 355 21717
imp 21718 89
imp 21719 89
all 21720
imp 21721 89
spec 487 3297 2506
spec 21722 17 21723
imp 363 89
all 21725
imp 21726 89
spec 21725 1 2506
= 21712 255
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
imp 355 21733
imp 21734 89
imp 21735 363
* 781 1
+ 21737 5
= 21738 500
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
imp 13314 21743
imp 21744 89
imp 21745 13323
all 21746
= 324 391
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
imp 313 21752
imp 21753 89
= 391 315
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
imp 313 21759
imp 21760 89
imp 21754 21761
all 21762
all 21763
spec 492 127 2506
spec 21764 17 21765
spec 21747 5 21766
spec 21736 1 21767
mp 331 21768 2506
mp 322 21728 21769
intro 21770
mp 21727 2506 21771
intro 21772
gen 21773
mp 21711 21724 21774
intro 21775
dne 21776
gen 21777
gen 21778
gen 21779
mp 499 21709 21780
intro 21781
mp 313 2506 2506
intro 21783
intro 21784
mp 330 2506 21785
intro 21786
dne 21787
mp 313 2506 21788
mp 328 2506 2506
intro 21790
intro 21791
mp 330 2506 21792
intro 21793
dne 21794
spec 346 1 2506
+ 15947 17
= 21797 42
= 851 343
spec 66 309 2506
spec 21799 1 21800
refl 324
law 21802
subst 21798 323 314 21801 21803
= 1 21797
subst 21805 324 142 2506 21803
subst 10683 324 315 21804 21806
mp 316 21796 21807
intro 21808
mp 348 2506 21809
intro 21810
gen 21811
mp 327 21795 21812
intro 21813
dne 21814
mp 319 21789 21815
intro 21816
intro 21817
gen 21818
gen 21819
gen 21820
gen 21821
mp 493 21782 21822
intro 21823
= 294 183
imp 21825 89
all 21826
imp 21827 89
imp 21828 89
imp 293 21829
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
imp 486 21834
all 21835
= 12808 0
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
imp 12807 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
ind 486
+ 58 0
= 21848 0
imp 21849 89
all 21850
imp 21851 89
imp 21852 89
imp 475 21853
imp 21854 89
spec 21844 0 2506
* 208 0
+ 21857 0
= 21858 0
spec 21850 0 2506
* 6 0
+ 21861 0
= 21862 1
mul0 208
law 21864
add0 21857
law 21866
subst 21863 21857 0 21865 21867
mp 21859 21860 21868
intro 21869
mp 21852 20351 21870
intro 21871
mp 21855 21856 21872
intro 21873
mp 21846 21847 21874
+ 264 5
= 21876 276
imp 21877 89
all 21878
imp 21879 89
imp 21880 89
imp 9777 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
mp 480 2506 2506
intro 21887
intro 21888
mp 482 2506 21889
intro 21890
dne 21891
+ 19007 5
= 21893 253
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
imp 12834 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
= 6 276
imp 21904 89
= 6777 253
imp 21906 89
all 21907
imp 21908 89
+ 264 183
= 21910 276
imp 21911 89
all 21912
imp 21913 89
imp 21914 89
imp 21909 21915
imp 21916 89
spec 21901 6 2506
imp 5309 89
imp 21919 6802
imp 6922 21920
spec 225 6 2506
spec 21921 276 21922
mp 15201 21923 2506
mp 21905 21924 2506
mp 21909 2506 21925
+ 281 6
= 21927 183
spec 21912 1 2506
+ 261 183
= 21930 1
s 294
+ 261 17
s 21933
= 21934 208
refl 21932
law 21936
subst 21935 294 17 2506 21937
addS 281 5
law 21939
subst 21931 21932 183 21938 21940
mp 21928 21929 21941
intro 21942
mp 21914 21926 21943
intro 21944
mp 21917 21918 21945
intro 21946
mp 21903 2506 21947
intro 21948
+ 264 0
= 21950 276
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 10631 21955
imp 21956 89
spec 21901 0 2506
spec 475 127 2506
mp 10631 2506 21959
* 276 208
+ 21961 0
= 21962 183
spec 21952 208 2506
* 253 6
+ 21965 0
= 21966 1
+ 281 276
+ 261 253
= 21969 1
+ 64 1
+ 64 183
= 21971 21972
= 1 253
subst 8142 6 276 2506 20634
refl 276
law 21976
subst 21974 276 6 21975 21977
+ 58 6
refl 21979
law 21980
subst 21973 6 276 21978 21981
subst 21970 21927 183 21941 21982
mulS 276 1
law 21984
add0 21961
law 21986
subst 21967 21961 21968 21985 21987
subst 21967 21968 183 21983 21988
mp 21963 21964 21989
intro 21990
mp 21954 21960 21991
intro 21992
mp 21957 21958 21993
intro 21994
mp 21903 2506 21995
intro 21996
mp 21905 21949 21997
intro 21998
dne 21999
mp 21903 2506 22000
intro 22001
gen 22002
mp 479 21892 22003
intro 22004
dne 22005
intro 22006
mp 293 2506 2506
intro 22008
intro 22009
mp 482 2506 22010
intro 22011
dne 22012
mp 293 22007 22013
mp 21886 2506 22014
intro 22015
gen 22016
mp 485 2506 22017
intro 22018
dne 22019
intro 22020
gen 22021
mp 21836 21875 22022
gen 22023
mp 488 21824 22024
intro 22025
gen 10992
mp 476 22026 22027
intro 22028
= 254 13534
imp 22030 89
all 22031
imp 22032 89
+ 13539 142
= 127 22034
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
imp 22033 22039
imp 22040 89
imp 13547 10421
imp 22041 22042
= 184 13497
imp 22044 89
all 22045
imp 22046 89
+ 13502 17
= 142 22048
imp 22049 89
all 22050
imp 22051 89
imp 22052 89
imp 22047 22053
imp 22054 89
= 7 13497
imp 22056 89
all 22057
imp 22058 89
+ 13502 5
= 142 22060
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
imp 22059 22065
imp 22066 89
imp 22067 119
imp 22055 22068
all 22069
= 500 344
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
imp 342 22075
imp 22076 89
= 500 356
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
imp 355 22082
imp 22083 89
imp 22084 119
imp 22077 22085
all 22086
all 22087
all 22088
spec 369 5 2506
spec 22089 1 22090
spec 367 0 22091
spec 22070 17 22092
spec 22043 0 22093
mp 456 22094 2506
mp 386 22095 2506
intro 22096
mp 456 2506 2506
intro 22098
intro 22099
mp 458 2506 22100
intro 22101
dne 22102
mp 456 22097 22103
intro 22104
mp 443 2506 2506
intro 22106
intro 22107
mp 458 2506 22108
intro 22109
dne 22110
mp 443 22105 22111
intro 22112
mp 459 2506 2506
intro 22114
intro 22115
mp 461 2506 22116
intro 22117
dne 22118
mp 459 22113 22119
intro 22120
mp 461 2506 14275
intro 22122
dne 22123
mp 386 22121 22124
intro 22125
mp 462 22126 2506
mp 1221 2506 22127
intro 22128
gen 22129
mp 464 2506 22130
intro 22131
dne 22132
mp 1241 2506 22133
intro 22134
gen 22135
mp 467 2506 22136
intro 22137
dne 22138
intro 22139
gen 22140
gen 22141
mp 471 22029 22142
intro 22143
+ 851 17
= 22145 255
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 342 22150
imp 22151 89
+ 16106 127
= 22153 500
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
imp 15928 22158
imp 22159 89
= 7 3162
imp 22161 89
all 22162
imp 22163 89
+ 16106 5
= 22165 500
imp 22166 89
all 22167
imp 22168 89
imp 22169 89
imp 22164 22170
imp 22171 89
imp 22172 1454
imp 22160 22173
+ 16118 17
= 22175 391
imp 22176 89
all 22177
imp 22178 89
imp 22179 89
imp 15338 22180
imp 22181 89
= 7 15334
imp 22183 89
all 22184
imp 22185 89
+ 16118 5
= 22187 391
imp 22188 89
all 22189
imp 22190 89
imp 22191 89
imp 22186 22192
imp 22193 89
imp 22194 119
imp 22182 22195
all 22196
= 282 506
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
imp 280 22202
imp 22203 89
= 294 506
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
imp 293 22209
imp 22210 89
imp 22211 119
imp 22204 22212
all 22213
all 22214
spec 306 142 2506
spec 22215 308 22216
spec 22197 5 22217
spec 22174 1 22218
+ 15312 5
= 500 22220
imp 22221 89
all 22222
imp 22223 89
imp 22224 89
imp 22164 22225
imp 22226 89
imp 22227 22172
+ 16140 5
= 22229 391
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
imp 894 22234
imp 22235 89
imp 903 22236
all 22237
= 506 315
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 313 22243
imp 22244 89
= 324 506
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
imp 313 22250
imp 22251 89
imp 22245 22252
all 22253
all 22254
spec 335 142 2506
spec 22255 127 22256
spec 22238 17 22257
spec 22228 5 22258
mp 351 22259 2506
mp 22152 22219 22260
spec 22228 1 22258
mp 363 22262 2506
mp 21735 22261 22263
intro 22264
intro 22265
gen 22266
gen 22267
gen 22268
gen 22269
gen 22270
mp 370 22144 22271
intro 22272
mp 321 2506 21785
intro 22274
dne 22275
mp 313 2506 22276
spec 22147 1 2506
= 21797 1
subst 22279 315 142 15872 21804
mp 325 22278 22280
intro 22281
mp 22149 2506 22282
intro 22283
gen 22284
mp 318 15865 22285
intro 22286
dne 22287
mp 328 22277 22288
intro 22289
intro 22290
gen 22291
gen 22292
gen 22293
gen 22294
mp 336 22273 22295
intro 22296
imp 266 89
all 22298
= 262 21933
= 4491 3202
= 142 127
imp 22301 22302
spec 10802 17 10803
spec 22303 261 22304
+ 19439 142
= 22306 1
= 500 1
+ 19007 127
+ 19439 127
= 22309 22310
imp 727 1454
imp 136 22312
spec 229 5 2506
spec 22313 1 22314
= 444 256
imp 22316 89
all 22317
imp 22318 89
= 254 501
imp 22320 89
all 22321
imp 22322 89
+ 572 127
= 22324 500
+ 19007 142
= 22326 500
imp 22327 219
imp 22325 22328
imp 22323 22329
= 7181 1115
imp 22331 89
all 22332
imp 22333 89
+ 1849 142
= 22335 391
* 501 1
+ 22337 255
= 22338 391
imp 22339 219
imp 22336 22340
imp 22334 22341
all 22342
= 8035 1934
imp 22344 89
all 22345
imp 22346 89
+ 2666 255
= 22348 506
* 1115 1
+ 22350 17
= 22351 506
imp 22352 219
imp 22349 22353
imp 22347 22354
all 22355
all 22356
= 254 4013
imp 22358 89
all 22359
imp 22360 89
+ 7213 127
= 22362 555
* 1934 1
+ 22364 17
= 22365 555
imp 22366 219
imp 22363 22367
imp 22361 22368
all 22369
all 22370
all 22371
all 10732
spec 274 255 2506
spec 22373 142 22374
spec 22372 17 22375
spec 22357 127 22376
spec 22343 1 22377
spec 22330 5 22378
mp 22319 22379 2506
mp 266 22380 2506
mp 263 22381 2506
mp 123 22315 22382
= 7181 501
imp 22384 89
all 22385
imp 22386 89
= 22306 500
= 22309 500
imp 22389 727
imp 22388 22390
imp 22387 22391
= 8035 1115
imp 22393 89
all 22394
imp 22395 89
+ 1849 255
= 22397 391
+ 22337 142
= 22399 391
imp 22400 219
imp 22398 22401
imp 22396 22402
all 22403
= 10776 1934
imp 22405 89
all 22406
imp 22407 89
+ 2666 500
= 22409 506
imp 22410 22353
imp 22408 22411
all 22412
all 22413
spec 22372 127 22375
spec 22414 17 22415
spec 22404 5 22416
spec 22392 1 22417
mp 260 22418 2506
mp 263 22419 2506
mp 266 22420 2506
mp 219 22383 22421
subst 1242 5 1 22422 4128
subst 1153 1 5 22423 10964
refl 21933
law 22425
subst 22311 5 1 22424 22426
= 1 22324
refl 265
law 22429
subst 22428 265 255 2506 22430
subst 22308 265 21933 22427 22431
subst 22307 255 21933 22432 2506
mp 22300 22305 22433
mp 21041 2506 22434
intro 22435
gen 22436
mp 22299 2506 22437
intro 22438
dne 22439
mp 37 2506 22440
intro 22441
gen 22442
mp 285 2506 22443
intro 22444
dne 22445
intro 22446
mp 298 2506 2506
intro 22448
intro 22449
mp 300 2506 22450
intro 22451
dne 22452
mp 298 22447 22453
intro 22454
mp 300 2506 22010
intro 22456
dne 22457
mp 293 22455 22458
intro 22459
mp 301 22460 2506
intro 22461
mp 286 2506 2506
intro 22463
intro 22464
mp 288 2506 22465
intro 22466
dne 22467
mp 286 22462 22468
intro 22469
intro 12850
intro 22471
mp 288 2506 22472
intro 22473
dne 22474
mp 280 22470 22475
intro 22476
mp 289 22477 2506
intro 22478
intro 22479
gen 22480
gen 22481
gen 22482
gen 22483
mp 307 22297 22484
intro 22485
s 22306
+ 22487 1
= 22488 22306
imp 22489 89
all 22490
imp 22491 89
spec 196 262 2506
+ 22324 1
= 22494 22306
imp 22495 89
all 22496
imp 22497 89
= 22488 22324
imp 22499 89
all 22500
imp 22501 89
+ 21587 255
s 22503
+ 22504 1
* 501 17
+ 22506 142
= 22505 22507
imp 22508 89
all 22509
imp 22510 89
+ 22507 1
= 22512 5
imp 22513 89
all 22514
imp 22515 89
= 22505 5
imp 22517 89
all 22518
imp 22519 89
imp 22516 22520
imp 22511 22521
* 1115 142
+ 22523 500
s 22524
+ 22525 1
= 22526 17
imp 22527 89
all 22528
imp 22529 89
= 22526 5
imp 22531 89
all 22532
imp 22533 89
imp 123 22534
imp 22530 22535
all 22536
s 262
spec 140 22538 2506
spec 22537 265 22539
spec 22522 262 22540
+ 19439 256
+ 22542 1
= 22543 22324
imp 22544 89
all 22545
imp 22546 89
= 22488 22542
imp 22548 89
all 22549
imp 22550 89
+ 21587 501
= 22505 22552
imp 22553 89
all 22554
imp 22555 89
+ 22552 1
= 22557 5
imp 22558 89
all 22559
imp 22560 89
imp 22561 22520
imp 22556 22562
spec 22537 21969 22539
spec 22563 265 22564
+ 19439 253
+ 22566 1
= 22567 22542
imp 22568 89
all 22569
imp 22570 89
= 22488 22566
imp 22572 89
all 22573
imp 22574 89
+ 21587 256
= 22505 22576
imp 22577 89
all 22578
imp 22579 89
+ 22576 1
= 22581 5
imp 22582 89
all 22583
imp 22584 89
imp 22585 22520
imp 22580 22586
+ 261 276
spec 22537 22588 22539
spec 22587 21969 22589
= 22538 22588
= 22487 1
imp 22592 22520
spec 125 22538 2506
spec 22593 22588 22594
= 1 22566
addS 261 127
law 22597
refl 22588
law 22599
subst 22596 22588 22538 22598 22600
mp 22591 22595 22601
mp 22575 22590 22602
+ 19439 1
= 22604 19439
imp 22605 89
all 22606
imp 22607 89
+ 21587 1
= 22609 21587
imp 22610 89
all 22611
imp 22612 89
+ 21587 5
= 22581 22614
imp 22615 89
all 22616
imp 22617 89
imp 10866 22618
imp 22613 22619
+ 22523 1
= 22621 22523
imp 22622 89
all 22623
imp 22624 89
+ 22523 17
+ 22626 1
+ 22523 5
= 22627 22628
imp 22629 89
all 22630
imp 22631 89
imp 123 22632
imp 22625 22633
all 22634
+ 14127 1
= 22636 127
imp 22637 89
all 22638
imp 22639 89
+ 14127 17
+ 22641 1
= 22642 150
imp 22643 89
all 22644
imp 22645 89
imp 123 22646
imp 22640 22647
all 22648
all 22649
spec 159 261 2506
spec 22650 261 22651
spec 22635 276 22652
spec 22620 253 22653
spec 107 261 2506
mp 22608 22654 22655
mp 260 22656 2506
mp 22571 22603 22657
mp 22551 22565 22658
+ 572 1
= 22660 22324
imp 22661 89
all 22662
imp 22663 89
= 22543 572
imp 22665 89
all 22666
imp 22667 89
= 22557 22506
imp 22669 89
all 22670
imp 22671 89
+ 22506 1
= 22673 5
imp 22674 89
all 22675
imp 22676 89
imp 22677 22561
imp 22672 22678
+ 22523 1115
+ 22680 1
= 22681 17
imp 22682 89
all 22683
imp 22684 89
= 22681 5
imp 22686 89
all 22687
imp 22688 89
imp 123 22689
imp 22685 22690
all 22691
spec 140 21969 2506
spec 22692 264 22693
spec 22679 265 22694
* 256 183
+ 22696 1
= 22697 572
imp 22698 89
all 22699
imp 22700 89
= 22543 22696
imp 22702 89
all 22703
imp 22704 89
* 501 276
= 22557 22706
imp 22707 89
all 22708
imp 22709 89
+ 22706 1
= 22711 5
imp 22712 89
all 22713
imp 22714 89
imp 22715 22561
imp 22710 22716
spec 22692 21965 22693
spec 22717 264 22718
= 21969 21965
= 22542 1
imp 22721 22561
spec 125 21969 2506
spec 22722 21965 22723
= 1 22696
mulS 253 5
law 22726
refl 21965
law 22728
subst 22725 21965 21969 22727 22729
mp 22720 22724 22730
mp 22705 22719 22731
= 22711 1849
imp 22733 89
all 22734
imp 22735 89
imp 6922 22736
imp 21586 22737
= 10776 1115
imp 22739 89
all 22740
imp 22741 89
* 1115 17
+ 22743 1
= 22744 2666
imp 22745 89
all 22746
imp 22747 89
imp 123 22748
imp 22742 22749
all 22750
= 14027 127
imp 22752 89
all 22753
imp 22754 89
* 1934 17
+ 22756 1
= 22757 163
imp 22758 89
all 22759
imp 22760 89
imp 123 22761
imp 22755 22762
all 22763
all 22764
spec 172 253 2506
spec 22765 253 22766
spec 22751 6 22767
spec 22738 1 22768
mp 21582 22769 21625
mp 201 22770 2506
mp 22701 22732 22771
mp 22668 22695 22772
= 265 265
spec 22662 17 2506
mp 22774 22775 22430
intro 22776
mp 22664 22773 22777
mp 22547 22659 22778
mp 22502 22541 22779
= 265 262
= 22324 1
imp 22782 22516
spec 125 265 2506
spec 22783 262 22784
= 1 22306
refl 262
law 22787
subst 22786 262 255 2506 22788
subst 22782 255 262 22789 2506
mp 22781 22785 22790
mp 22498 22780 22791
mp 22492 22493 22792
intro 22793
imp 219 89
spec 251 1 2506
spec 250 5 22796
mp 22795 22797 2506
mp 201 22794 22798
intro 22799
dne 22800
intro 22801
intro 22802
intro 22803
gen 22804
gen 22805
gen 22806
gen 22807
gen 22808
gen 22809
mp 275 22486 22810
intro 22811
imp 1153 89
spec 224 5 18238
mp 219 22814 12561
spec 20539 1 20540
subst 1153 1 5 2506 10964
mp 119 22816 22817
mp 123 2506 22818
intro 22819
mp 22813 22815 22820
intro 22821
gen 22822
gen 22823
mp 252 22812 22824
intro 22825
imp 132 89
= 236 235
= 235 9439
imp 22829 9829
imp 18867 22830
= 9439 236
imp 22832 1453
imp 16002 22833
all 22834
spec 241 5 2506
spec 22835 17 22836
spec 22831 1 22837
imp 20382 772
spec 221 17 2506
spec 22839 5 22840
mp 22827 22841 2506
mp 779 22838 22842
= 1 5183
refl 235
law 22845
subst 22844 235 236 2506 22846
mp 22828 22843 22847
subst 1242 5 17 22848 4128
mp 37 2506 22849
intro 22850
= 9439 235
imp 22852 21041
imp 147 22853
* 142 208
= 22855 236
imp 22856 10443
imp 6972 22857
all 22858
spec 241 17 2506
spec 22859 5 22860
spec 22854 1 22861
mp 132 22862 2506
mp 237 22863 2506
mp 37 2506 22864
intro 22865
mp 22827 22851 22866
intro 22867
dne 22868
intro 22869
gen 22870
gen 22871
gen 22872
mp 245 22826 22873
intro 22874
= 20026 0
= 142 143
= 1 16684
refl 3760
law 22879
subst 22878 3760 127 10179 22880
subst 22877 0 1 10965 22881
subst 12430 128 17 2506 22882
intro 22883
= 21971 0
= 5349 0
imp 22886 206
spec 233 64 2506
spec 22887 1 22888
+ 3298 5
= 22890 1
= 1 20391
mulS 1 5
law 22893
refl 20026
law 22895
subst 22892 20026 21971 22894 22896
subst 22891 20026 0 2506 22897
mp 22885 22889 22898
mp 206 22884 22899
intro 22900
+ 5183 20026
+ 5183 0
= 22902 22903
+ 1 20391
= 22905 3234
= 20391 0
imp 22906 22907
+ 1 20396
= 22909 13
= 20396 5
imp 22910 22911
all 22912
spec 46 20026 2506
spec 22913 0 22914
spec 22908 5183 22915
* 142 183
+ 22917 20391
= 22918 1
* 128 6
* 4247 183
= 22921 1
* 17 6
* 127 183
= 22924 1
+ 22917 0
= 1 22926
add0 5183
law 22928
refl 22903
law 22930
subst 22927 22903 5183 22929 22931
= 1 22917
refl 5183
law 22934
subst 22933 5183 22923 2506 22935
subst 22925 5183 22903 22932 22936
= 22921 5185
refl 22920
law 22939
subst 22938 128 17 2506 22940
subst 22922 22923 22903 22937 22941
+ 3191 127
+ 64 22943
+ 1 22944
= 1 22921
* 3202 3199
* 4516 4166
= 22948 1
+ 5201 22943
+ 5203 1
= 22951 5350
spec 22 64 4535
spec 22952 22943 22953
* 127 3199
+ 5240 22955
* 142 4166
+ 5243 22957
= 22958 1
+ 5201 22955
+ 5203 22957
= 22961 22951
= 22957 1
spec 4492 3191 4493
+ 17291 163
+ 9034 161
= 22966 1
+ 127 163
+ 142 161
= 22969 143
refl 22968
law 22971
subst 22970 163 3191 6416 22972
= 22966 19376
spec 53 127 2506
refl 22965
law 22976
subst 22974 17291 127 22975 22977
subst 22967 22968 3192 22973 22978
* 142 371
+ 9034 1344
= 22980 22981
spec 19167 51 19168
spec 22982 5 22983
subst 22963 22965 3192 22979 22984
subst 22963 3192 22943 22964 22985
refl 22960
law 22987
subst 22962 22955 22943 22986 22988
+ 1 22957
= 22958 22990
refl 22956
law 22992
subst 22991 5240 5201 5264 22993
subst 22959 22960 22950 22989 22994
* 4516 1
+ 59 1344
= 22996 22997
spec 79 127 16594
spec 22998 3199 22999
subst 22949 22956 22950 22995 23000
subst 22949 22950 22945 22954 23001
* 3202 6
* 4516 183
= 23004 22996
refl 23003
law 23006
subst 23005 6 3199 5323 23007
subst 22938 128 3202 4494 22940
subst 22922 23003 22947 23008 23009
subst 22922 22947 22945 23002 23010
subst 22946 22920 22945 23011 22940
+ 22943 5201
+ 1570 142
+ 23014 5203
= 23015 1
+ 64 127
+ 1 23017
+ 3191 23018
+ 3298 142
+ 5 23020
+ 1570 23021
= 23022 1
+ 3191 23017
+ 1 23024
+ 1570 23020
+ 5 23026
= 23027 8
+ 1570 5349
+ 3298 6343
= 23029 23030
spec 6358 64 6359
spec 23031 127 23032
refl 23025
law 23034
subst 23028 23024 22944 23033 23035
spec 6358 1 6359
spec 18387 23017 23037
subst 23023 23025 22945 23036 23038
+ 127 5201
+ 3191 23040
+ 142 5203
+ 1570 23042
= 23043 6343
= 23042 1
+ 127 64
+ 1 23046
+ 142 3298
+ 5 23048
= 23049 8
spec 4492 64 4493
refl 23047
law 23052
subst 23050 23046 23017 23051 23053
spec 4230 64 16907
subst 23045 23047 23018 23054 23055
refl 23041
law 23057
subst 23044 23040 23018 23056 23058
+ 23014 1
+ 1570 143
= 23060 23061
+ 2234 5
+ 23063 1
= 23064 6354
all 23065
spec 23 3191 2506
spec 23066 127 23067
spec 23062 5201 23068
subst 23016 23041 23019 23059 23069
subst 23016 23019 22945 23039 23070
+ 22943 20026
+ 23014 20391
= 23073 23060
= 20391 1
= 20391 59
subst 23076 6 3199 5323 22896
subst 23075 5240 5201 5264 23077
refl 23072
law 23079
subst 23074 20026 5201 23078 23080
= 22918 22905
= 22917 1
= 22917 1344
subst 23084 6 3199 5323 22935
subst 23083 22955 22943 22986 23085
refl 22902
law 23087
subst 23082 5183 22943 23086 23088
subst 22919 23072 23013 23081 23089
subst 22919 23013 22945 23071 23090
subst 22919 22945 22920 23012 23091
subst 22919 22920 22903 22942 23092
mp 22904 22916 23093
mp 22876 22901 23094
mp 21041 2506 23095
intro 23096
gen 23097
mp 131 2506 23098
intro 23099
dne 23100
intro 23101
intro 23102
gen 23103
gen 23104
gen 23105
mp 242 22875 23106
intro 23107
= 8568 0
= 208 0
imp 23109 23110
imp 232 23111
all 23112
= 3234 0
imp 23114 10944
ind 232
mp 23115 23116 10959
= 9 0
nz 8
law 23119
addS 5 1
law 23121
subst 8570 8568 9 23122 8574
subst 8567 8568 0 2506 23123
mp 23118 23120 23124
intro 23125
dne 23126
intro 23127
intro 23128
gen 23129
mp 23113 23117 23130
gen 23131
mp 234 23108 23132
intro 23133
spec 15252 1 15253
spec 6924 5 23135
spec 13912 1 13913
mp 123 23137 2506
mp 202 23138 2506
mp 201 23136 23139
mp 219 23140 2506
mp 15238 15239 23141
intro 23142
dne 23143
intro 23144
intro 23145
gen 23146
gen 23147
mp 230 23134 23148
intro 23149
mp 207 20302 2506
= 254 127
imp 23152 89
all 23153
imp 23154 89
spec 23153 1 2506
+ 253 5
= 23157 1
= 1 148
refl 150
law 23160
subst 23159 150 17 2506 23161
subst 1222 17 150 23162 5066
= 23157 143
+ 4168 1
+ 4223 5
= 23166 1
+ 4223 1
= 23168 4499
spec 5234 127 5235
spec 23169 1 23170
subst 23167 4226 4483 4497 23171
= 23157 13
refl 444
law 23174
subst 23173 276 4168 17452 23175
subst 23158 23165 4483 23172 23176
subst 23158 4483 4480 4514 23177
subst 23164 208 5 12803 23178
subst 23158 150 17 23163 23179
mp 6915 23156 23180
intro 23181
mp 23155 2506 23182
intro 23183
gen 23184
mp 211 23151 23185
intro 23186
dne 23187
mp 6918 2506 23188
intro 23189
= 127 128
subst 23191 0 1 10965 3766
subst 10421 25 5 2506 23192
mp 37 2506 23193
intro 23194
dne 23195
mp 6918 2506 23196
intro 23197
mp 207 23190 23198
intro 23199
dne 23200
mp 6918 2506 23201
intro 23202
gen 23203
mp 122 2506 23204
intro 23205
dne 23206
intro 23207
intro 23208
gen 23209
gen 23210
mp 226 23150 23211
intro 23212
imp 201 89
= 8 183
imp 23215 89
all 23216
imp 23217 89
imp 23214 23218
all 23219
imp 221 23220
all 23221
imp 112 89
imp 23223 1194
all 23224
ind 221
mp 112 2506 6994
intro 23227
dne 23228
intro 23229
gen 23230
mp 23225 23226 23231
spec 189 17 6929
spec 22839 1 2506
imp 936 10659
spec 190 17 2506
spec 23235 1 23236
mp 136 23237 2506
subst 10635 208 5 12803 23238
mp 6918 2506 23239
intro 23240
mp 735 23234 23241
mp 727 23233 23242
subst 20378 208 5 12803 23243
mp 9693 2506 23244
intro 23245
gen 23246
mp 211 23151 23247
intro 23248
dne 23249
mp 23218 2506 23250
intro 23251
spec 112 6 2506
subst 20311 0 1 10965 23253
mp 23218 2506 23254
intro 23255
mp 207 23252 23256
intro 23257
dne 23258
intro 23259
gen 23260
intro 23261
gen 23262
mp 23222 23232 23263
mp 222 23213 23264
intro 23265
imp 23110 89
= 6 208
imp 23268 89
all 23269
imp 23270 89
imp 23267 23271
imp 213 23272
all 23273
imp 10944 89
= 0 208
imp 23276 89
all 23277
imp 23278 89
imp 23275 23279
ind 213
mp 10944 2506 6997
intro 23282
dne 23283
intro 23284
mp 23280 23281 23285
= 208 208
spec 23269 1 2506
refl 208
law 23289
mp 23287 23288 23290
intro 23291
intro 23292
intro 23293
gen 23294
mp 23274 23286 23295
mp 214 23266 23296
intro 23297
mp 201 23136 2506
spec 125 1 2506
spec 124 5 23300
subst 1242 5 1 2506 4128
mp 1153 23301 23302
mp 219 23299 23303
mp 15238 15239 23304
intro 23305
intro 23306
gen 23307
gen 23308
mp 205 23298 23309
intro 23310
nz 1
law 23312
= 8568 3236
= 5406 3234
imp 23315 6821
+ 1 183
= 23317 13
= 183 5
imp 23318 23319
all 23320
spec 46 208 2506
spec 23321 0 23322
spec 23316 5 23323
subst 18873 5 3236 3772 2506
subst 8571 5338 7 18883 8576
subst 8571 7 3236 23325 23326
mp 23314 23324 23327
mp 23110 23313 23328
mp 89 2506 23329
intro 23330
gen 23331
mp 194 2506 23332
intro 23333
dne 23334
intro 23335
gen 23336
mp 197 23311 23337
intro 23338
spec 10689 1 2506
+ 276 5
= 23341 208
= 1 150
refl 25
law 23344
subst 23343 25 5 2506 23345
subst 1242 5 25 23346 4128
= 23341 1
+ 51 42
s 25
s 150
= 1 23351
= 23351 1
+ 42 51
+ 11835 51
= 23355 1
+ 1 4166
spec 4522 17 4524
+ 1 4196
+ 5 4198
= 23360 8
refl 23359
law 23362
subst 23361 4196 4166 4197 23363
+ 11835 1
= 23365 5219
spec 22 17 4535
spec 23366 51 23367
subst 23356 23359 23357 23364 23368
subst 23356 23357 23349 23358 23369
s 42
= 1 23355
+ 42 0
s 23373
+ 11835 0
s 23375
= 23376 208
add0 42
law 23378
refl 23374
law 23380
subst 23377 23373 42 23379 23381
addS 42 0
law 23383
subst 23356 23374 23371 23382 23384
refl 23354
law 23386
subst 23372 23354 23371 23385 23387
= 23351 208
refl 23350
law 23390
subst 23389 25 42 11870 23391
subst 23353 23371 23354 23388 23392
subst 23353 23354 23349 23370 23393
subst 23352 23350 23349 23394 23391
+ 4168 5
= 23396 1
+ 51 150
= 23398 371
refl 5230
law 23400
subst 23399 25 42 11870 23401
= 23165 4226
spec 5234 17 5235
spec 23403 1 23404
subst 23397 5230 23349 23402 23405
= 23341 13
refl 184
law 23408
subst 23407 183 4166 4213 23409
subst 23348 5229 23349 23406 23410
subst 23348 23349 23350 23395 23411
subst 23342 25 5 23347 23412
mp 185 23340 23413
intro 23414
mp 10691 2506 23415
intro 23416
gen 23417
mp 122 2506 23418
intro 23419
dne 23420
intro 23421
gen 23422
gen 23423
mp 191 23339 23424
intro 23425
spec 145 1 2506
+ 128 5
= 23428 18
= 4248 128
= 4247 127
imp 23430 23431
= 14696 8
= 14695 5
imp 23433 23434
all 23435
spec 40 128 2506
spec 23436 17 23437
spec 23432 5 23438
+ 4247 17
= 23440 1
+ 1 11835
+ 148 5
= 1 23443
= 23443 1
+ 4161 5
= 23446 1
+ 5 3202
spec 32 127 5223
+ 17 4247
= 23450 25
refl 5219
law 23452
subst 23451 128 3202 4494 23453
+ 4161 1
+ 17 143
= 23455 23456
spec 16431 127 16432
spec 23457 1 23458
subst 23447 5219 23448 23454 23459
subst 23447 23448 23442 23449 23460
= 23443 13
refl 174
law 23463
subst 23462 150 11835 12157 23464
subst 23445 23365 23442 23461 23465
subst 23444 174 23442 23466 23464
+ 3202 5
+ 4516 17
= 23469 1
+ 1 150
+ 5 148
= 23472 8
refl 23471
law 23474
subst 23473 150 11835 12157 23475
spec 4534 5 4536
subst 23470 23471 23442 23476 23477
= 23440 42
refl 23428
law 23480
subst 23479 128 3202 4494 23481
subst 23441 23468 23442 23478 23482
subst 23441 23442 174 23467 23483
subst 23441 174 18 2506 23484
mp 23429 23439 23485
mp 129 23427 23486
intro 23487
mp 147 2506 23488
intro 23489
gen 23490
mp 177 2506 23491
intro 23492
dne 23493
intro 23494
gen 23495
gen 23496
gen 23497
mp 182 23426 23498
intro 23499
+ 6499 1
= 23501 161
imp 23502 89
all 23503
imp 23504 89
+ 2275 1
= 23506 6499
imp 23507 89
all 23508
imp 23509 89
+ 3191 1344
+ 6499 23511
= 23512 161
spec 23508 23511 2506
+ 1570 64
+ 2275 23515
= 23516 3225
= 1 16324
refl 856
law 23519
subst 23518 856 142 2506 23520
subst 2819 142 856 23521 10810
* 16324 5
+ 1570 23523
+ 2275 23524
* 16324 1
= 23525 23526
= 1 4247
subst 23528 128 17 2506 4320
subst 1222 17 128 23529 5066
= 23525 1
+ 3191 2234
+ 9458 23532
+ 64 23533
* 856 128
* 16324 4247
= 1 23536
= 23536 1
+ 5 255
* 23539 3202
+ 17 500
* 23541 4516
= 23542 1
+ 64 3191
+ 9458 2234
+ 23544 23545
+ 3298 1570
+ 11592 3266
+ 23547 23548
= 23549 1
+ 3191 23545
+ 64 23551
+ 1570 23548
+ 3298 23553
= 23554 5349
+ 1570 16402
+ 11592 6343
= 23556 23557
spec 6358 9458 6359
spec 23558 2234 23559
refl 23552
law 23561
subst 23555 23551 23533 23560 23562
+ 23547 1
= 23564 23030
spec 5394 3191 5395
spec 23565 23545 23566
subst 23550 23552 23534 23563 23567
* 5 3202
* 255 3202
+ 23569 23570
* 17 4516
* 500 4516
+ 23572 23573
= 23574 1
+ 23544 23570
+ 23547 23573
= 23577 23564
= 23573 1
+ 1311 6499
+ 4764 2275
= 23581 1
+ 9458 6499
+ 11592 2275
= 23584 16402
spec 16968 127 16969
refl 23583
law 23587
subst 23585 6499 2234 23586 23588
+ 1 2275
= 23581 23590
refl 23580
law 23592
subst 23591 1311 9458 16970 23593
subst 23582 23583 23545 23589 23594
spec 12610 1 12611
spec 4767 127 23596
subst 23579 23580 23545 23595 23597
refl 23576
law 23599
subst 23578 23570 23545 23598 23600
+ 1 23573
= 23574 23602
= 23572 1
+ 59 3191
+ 69 1570
= 23606 6344
refl 23605
law 23608
subst 23607 59 64 18439 23609
spec 16537 1 16538
spec 72 127 23611
subst 23604 23605 23544 23610 23612
refl 23571
law 23614
subst 23603 23569 23544 23613 23615
subst 23575 23576 23546 23601 23616
* 23541 1
+ 70 4765
= 23618 23619
* 150 1
+ 701 59
= 23621 23622
all 23623
spec 80 5 2506
spec 23624 255 23625
spec 23620 3202 23626
subst 23543 23571 23546 23617 23627
subst 23543 23546 23534 23568 23628
* 23539 128
* 23541 4247
= 23631 23618
refl 23630
law 23633
subst 23632 128 3202 4494 23634
* 1 4247
= 23536 23636
spec 11939 5 11940
refl 23535
law 23639
subst 23637 856 23539 23638 23640
subst 23538 23630 23540 23635 23641
subst 23538 23540 23534 23629 23642
subst 23537 23535 23534 23643 23640
+ 9458 3191
+ 64 23645
+ 2234 23646
+ 11592 1570
+ 3298 23648
+ 3266 23649
= 23650 1
+ 2234 23645
+ 64 23652
+ 3266 23648
+ 3298 23654
= 23655 5349
= 23654 1
+ 2234 3191
+ 9458 23658
+ 3266 1570
+ 11592 23660
= 23661 16402
+ 3266 1
+ 1 3266
= 23663 23664
spec 15 2234 2506
spec 23665 3191 23666
refl 23659
law 23668
subst 23662 23658 23532 23667 23669
+ 3266 16402
+ 11592 23663
= 23671 23672
+ 2223 8
+ 2223 1
+ 5 23675
= 23674 23676
all 23677
spec 34 2234 2506
spec 23678 9458 23679
spec 23673 3191 23680
subst 23657 23659 23533 23670 23681
refl 23653
law 23683
subst 23656 23652 23533 23682 23684
+ 3266 5349
+ 3298 23663
= 23686 23687
spec 23678 64 23679
spec 23688 23645 23689
subst 23651 23653 23534 23685 23690
* 856 1
+ 3191 23692
+ 2234 23693
+ 3266 23524
= 23695 23663
= 23524 1
+ 64 9458
+ 3191 23698
+ 3298 11592
+ 1570 23700
= 23701 1
+ 3191 9458
+ 64 23703
+ 1570 11592
+ 3298 23705
= 23706 5349
spec 6345 9458 6346
refl 23704
law 23709
subst 23707 23703 23645 23708 23710
spec 23031 9458 23032
subst 23702 23704 23646 23711 23712
= 23524 6343
= 23523 1
* 23539 1
* 23541 5
= 23717 1
+ 59 1311
+ 69 4764
= 23720 1
+ 64 1311
+ 3298 4764
= 23723 5349
refl 23722
law 23725
subst 23724 1311 9458 16970 23726
= 23720 12581
refl 23719
law 23729
subst 23728 59 64 18439 23730
subst 23721 23722 23698 23727 23731
spec 23620 1 23626
subst 23718 23719 23698 23732 23733
= 23523 64
refl 23692
law 23736
subst 23735 856 23539 23638 23737
subst 23715 23716 23698 23734 23738
refl 23693
law 23740
subst 23714 23692 23698 23739 23741
subst 23697 23699 23646 23713 23742
refl 23694
law 23744
subst 23696 23693 23646 23743 23745
+ 1 23524
= 23525 23747
+ 6499 23693
refl 23749
law 23750
subst 23748 6499 2234 23586 23751
subst 23531 23694 23647 23746 23752
subst 23531 23647 23534 23691 23753
subst 23531 23534 23535 23644 23754
subst 23527 128 17 23530 23755
subst 23517 856 142 23522 23756
mp 23513 23514 23757
intro 23758
mp 23510 2506 23759
intro 23760
gen 23761
mp 131 2506 23762
intro 23763
dne 23764
mp 23505 2506 23765
intro 23766
gen 23767
mp 146 2506 23768
intro 23769
dne 23770
intro 23771
intro 23772
gen 23773
gen 23774
gen 23775
gen 23776
mp 173 23500 23777
intro 23778
+ 2185 1
= 23780 148
imp 23781 89
all 23782
imp 23783 89
+ 2188 1
= 23785 2185
imp 23786 89
all 23787
imp 23788 89
+ 2185 8
= 23790 148
spec 23787 8 2506
+ 2188 18
= 23793 3202
+ 16324 1
= 23793 23795
= 23793 1
+ 5 4220
+ 1 23798
+ 856 128
+ 16324 4247
= 1 23801
= 23801 1
+ 23539 3202
+ 23541 4516
= 23805 1
+ 1 4220
+ 5 23807
spec 32 4220 5223
+ 255 3202
+ 5 23810
+ 500 4516
+ 17 23812
= 23813 25
= 23812 1
+ 1 2185
+ 5 2188
= 23817 8
spec 11939 127 11940
refl 23816
law 23820
subst 23818 2185 4220 23819 23821
+ 391 8
+ 5 12067
= 23823 23824
all 23825
spec 34 255 2506
spec 23826 1 23827
spec 4188 127 23828
subst 23815 23816 23807 23822 23829
refl 23811
law 23831
subst 23814 23810 23807 23830 23832
+ 23541 1
+ 17 4186
= 23834 23835
spec 16431 255 16432
spec 23836 3202 23837
subst 23806 23811 23808 23833 23838
subst 23806 23808 23799 23809 23839
+ 23539 128
+ 23541 4247
= 23842 23834
refl 23841
law 23844
subst 23843 128 3202 4494 23845
+ 1 4247
= 23801 23847
refl 23800
law 23849
subst 23848 856 23539 23638 23850
subst 23803 23841 23804 23846 23851
subst 23803 23804 23799 23840 23852
subst 23802 23800 23799 23853 23850
+ 4220 13
+ 142 500
+ 23856 2398
= 23857 1
+ 1 23539
+ 127 23859
+ 5 23541
+ 142 23861
= 23862 1
+ 127 23539
+ 1 23864
+ 142 23541
+ 5 23866
= 23867 8
+ 142 25
= 23869 23456
spec 4504 5 4505
spec 23870 255 23871
refl 23865
law 23873
subst 23868 23864 23798 23872 23874
spec 4230 23539 16907
subst 23863 23865 23799 23875 23876
+ 255 13
+ 127 23878
+ 500 2398
+ 142 23880
= 23881 143
= 23880 1
+ 1 856
+ 5 16324
= 23885 8
refl 23884
law 23887
subst 23886 856 23539 23638 23888
spec 4188 5 23828
subst 23883 23884 23859 23889 23890
refl 23879
law 23892
subst 23882 23878 23859 23891 23893
+ 23856 1
+ 142 4186
= 23895 23896
= 12339 4501
all 23898
spec 23 127 2506
spec 23899 255 23900
spec 23897 13 23901
subst 23858 23879 23860 23894 23902
subst 23858 23860 23799 23877 23903
+ 4220 8
+ 23856 18
= 23906 23895
refl 23905
law 23908
subst 23907 8 13 5376 23909
+ 1 18
= 23793 23911
refl 23790
law 23913
subst 23912 2185 4220 23819 23914
subst 23797 23905 23855 23910 23915
subst 23797 23855 23799 23904 23916
subst 23797 23799 23800 23854 23917
subst 23796 128 17 23530 23918
subst 23794 856 142 23522 23919
mp 23791 23792 23920
intro 23921
mp 23789 2506 23922
intro 23923
gen 23924
mp 131 2506 23925
intro 23926
dne 23927
mp 23784 2506 23928
intro 23929
gen 23930
mp 146 2506 23931
intro 23932
dne 23933
intro 23934
intro 23935
gen 23936
gen 23937
gen 23938
gen 23939
mp 160 23779 23940
intro 23941
= 4228 17
spec 10676 8 2506
+ 255 18
= 23945 1
= 23945 13
= 1 14695
subst 23948 4247 127 2506 14828
subst 2808 127 4247 23949 5188
+ 1 4516
+ 14695 5
= 1 23952
= 23952 1
+ 15003 5
= 23955 1
+ 5 4491
spec 32 142 5223
+ 17 856
= 23959 25
spec 4176 1 4177
refl 4229
law 23962
subst 23960 143 4491 23961 23963
+ 15003 1
+ 17 4174
= 23965 23966
spec 16431 142 16432
spec 23967 1 23968
subst 23956 4229 23957 23964 23969
subst 23956 23957 23951 23958 23970
= 23952 13
spec 4176 5 4177
refl 4248
law 23974
subst 23972 4247 4516 23973 23975
subst 23954 4533 23951 23971 23976
subst 23953 4248 23951 23977 23975
+ 142 13
+ 255 2398
= 23980 1
+ 5 14695
= 23982 8
refl 23847
law 23984
subst 23983 4247 4516 23973 23985
spec 4189 1 4190
spec 4503 5 23987
subst 23981 23847 23951 23986 23988
= 23945 4174
refl 4228
law 23991
subst 23990 8 13 5376 23992
subst 23946 23979 23951 23989 23993
subst 23946 23951 4248 23978 23994
subst 23947 4247 127 23950 23995
subst 23946 128 17 23530 23996
mp 23943 23944 23997
intro 23998
mp 10678 2506 23999
intro 24000
gen 24001
mp 131 2506 24002
intro 24003
dne 24004
mp 16002 2506 24005
intro 24006
gen 24007
mp 131 2506 24008
intro 24009
dne 24010
intro 24011
intro 24012
gen 24013
gen 24014
gen 24015
mp 141 23942 24016
intro 24017
= 3236 1
spec 121 0 2506
= 3759 1
subst 24021 5 1 2506 3769
mp 24019 24020 24022
intro 24023
intro 24024
gen 24025
gen 24026
mp 126 24018 24027
intro 24028
= 3228 208
spec 115 51 2506
subst 1151 208 371 3250 23290
subst 3233 371 208 24032 3230
mp 24030 24031 24033
intro 24034
gen 24035
mp 118 24029 24036
intro 24037
spec 110 1 2506
mp 3 24039 5018
intro 24040
gen 24041
mp 113 24038 24042
intro 24043
= 3234 1
spec 105 0 2506
mp 24045 24046 3240
intro 24047
gen 24048
mp 108 24044 24049
intro 24050
* 1 0
= 24052 0
spec 100 0 2506
mul0 1
law 24055
mp 24053 24054 24056
intro 24057
gen 24058
mp 103 24051 24059
intro 24060
spec 95 1 2506
mp 56 24062 17031
intro 24063
gen 24064
mp 98 24061 24065
intro 24066
spec 90 51 2506
mp 53 24068 5254
intro 24069
gen 24070
mp 93 24067 24071
intro 24072
* 69 208
* 17 236
= 24074 24075
imp 84 24076
all 24077
* 59 0
* 5 24052
= 24079 24080
ind 84
* 69 0
= 24083 1
= 4976 70
= 1 4975
refl 24052
law 24087
subst 24086 24052 0 24056 24088
subst 24085 0 24052 24089 4981
subst 3684 4975 24080 24090 4982
mul0 59
law 24092
subst 24084 0 24080 24091 24093
mp 24081 24082 24094
* 757 6
= 24096 1
+ 82 69
* 757 5
+ 24099 757
= 24100 1
+ 83 69
+ 19510 757
= 24103 1
+ 59 5
* 17 24105
+ 69 17
* 127 24107
= 24108 701
= 1 22923
mulS 5 1
law 24111
refl 236
law 24113
subst 24110 236 24105 24112 24114
refl 24106
law 24116
subst 24109 24105 236 24115 24117
= 1 24108
* 127 1207
+ 19510 701
= 24120 24121
spec 17301 59 17302
spec 24122 5 24123
subst 24119 24106 24102 24124 24117
subst 24104 24106 24075 24118 24125
= 24100 18686
refl 24098
law 24128
subst 24127 82 83 2506 24129
subst 24101 24102 24075 24126 24130
mulS 69 1
law 24132
subst 24097 24098 24075 24131 24133
intro 24134
gen 24135
mp 24078 24095 24136
gen 24137
gen 24138
mp 87 24073 24139
intro 24140
* 2134 5
= 24142 1
* 1 18
* 5 2134
= 24145 1
+ 3188 64
+ 3191 3298
= 24148 1
+ 70 64
+ 163 3298
= 24151 6950
spec 66 1 2506
spec 65 5 24153
refl 24150
law 24155
subst 24152 64 59 24154 24156
= 24148 3313
spec 65 17 24153
refl 24147
law 24160
subst 24158 3188 70 24159 24161
subst 24149 24150 77 24157 24162
* 5 128
+ 3191 59
= 24164 24165
spec 73 17 5261
spec 24166 5 24167
subst 24146 24147 77 24163 24168
* 2134 1
* 1 2134
= 24170 24171
spec 66 18 2506
spec 24172 1 24173
subst 24143 24144 77 24169 24174
gen 24175
gen 24176
gen 24177
mp 81 24141 24178
intro 24179
* 17 8568
+ 69 235
= 24181 24182
imp 72 24183
all 24184
* 5 3234
+ 59 4975
= 24186 24187
ind 72
* 17 3236
= 24190 1
= 69 1
+ 59 0
+ 69 0
= 24194 1207
refl 24193
law 24196
subst 24195 0 4975 4982 24197
= 1 24194
add0 59
law 24200
subst 24199 24193 59 24201 24197
subst 24192 24193 24187 24198 24202
= 24190 70
refl 24186
law 24205
subst 24204 3234 1 3240 24206
subst 24191 59 24187 24203 24207
mp 24188 24189 24208
* 127 8569
= 24210 1
* 17 9
* 127 8556
= 24213 1
+ 68 17
* 127 18
+ 24216 127
= 24217 1
+ 71 17
+ 757 163
+ 24220 127
= 24221 1
+ 70 17
+ 69 24223
+ 163 127
+ 757 24225
= 24226 1407
mulS 17 1
law 24228
subst 22844 235 24223 24229 22846
refl 24224
law 24231
subst 24227 24223 235 24230 24232
+ 24220 1
+ 757 6950
= 24234 24235
+ 10424 1
+ 1438 8
= 24237 24238
all 24239
spec 23 69 2506
spec 24240 70 24241
spec 24236 17 24242
subst 24222 24224 24182 24233 24243
= 24217 3202
refl 24215
law 24246
subst 24245 68 71 2506 24247
subst 24218 24219 24182 24244 24248
mulS 17 8
law 24250
subst 24214 24215 24182 24249 24251
= 24210 701
refl 24181
law 24254
subst 24253 8568 9 23122 24255
subst 24211 24212 24182 24252 24256
intro 24257
gen 24258
mp 24185 24209 24259
gen 24260
gen 24261
mp 75 24180 24262
intro 24263
= 236 3297
imp 65 24265
all 24266
= 24052 48
ind 65
= 4975 1
subst 24270 0 48 3153 24056
mp 24268 24269 24271
= 22923 1
= 24107 1
spec 62 1 2506
spec 61 5 24275
subst 3303 3297 3301 24276 3324
= 24107 42
refl 24105
law 24279
subst 24278 59 64 2506 24280
subst 24274 3301 3297 24277 24281
subst 24273 24105 3297 24282 24112
intro 24283
gen 24284
mp 24267 24272 24285
gen 24286
mp 67 24264 24287
intro 24288
* 6 208
+ 236 208
= 24290 24291
imp 61 24292
all 24293
+ 24052 0
= 21857 24295
ind 61
= 21861 1
+ 4975 0
= 1 24299
add0 24052
law 24301
refl 24295
law 24303
subst 24300 24295 24052 24302 24304
subst 3684 24052 24295 24305 24089
subst 24298 0 24295 24306 21865
mp 24296 24297 24307
* 183 6
= 24309 1
+ 10703 183
= 24311 1
+ 60 6
+ 69 5
+ 24314 183
= 24315 1
+ 60 5
s 24317
+ 24314 17
s 24319
= 24320 1
+ 24105 1
s 24322
+ 24107 5
s 24324
= 24325 1
+ 24105 208
+ 24107 6
= 24328 5406
refl 24327
law 24330
subst 24329 24105 236 24115 24331
= 1 24328
addS 24105 1
law 24334
subst 24333 24327 24323 24335 24331
subst 24326 24327 24291 24332 24336
= 24320 208
+ 24314 1
+ 1207 5
= 24339 24340
+ 839 1
+ 1407 5
= 24342 24343
all 24344
spec 29 59 2506
spec 24345 1 24346
spec 24341 5 24347
refl 24318
law 24349
subst 24338 24317 24322 24348 24350
subst 24321 24323 24291 24337 24351
addS 60 5
law 24353
subst 24316 24318 24291 24352 24354
= 24311 23317
subst 24356 58 60 2506 21981
subst 24312 24313 24291 24355 24357
mulS 6 1
law 24359
subst 24310 21979 24291 24358 24360
intro 24361
gen 24362
mp 24294 24308 24363
gen 24364
mp 63 24289 24365
intro 24366
* 51 208
= 24368 208
imp 56 24369
all 24370
= 20787 0
ind 56
mp 24372 24373 20867
* 51 6
= 24375 1
+ 55 51
+ 372 51
= 24378 1
+ 55 0
s 24380
+ 372 0
s 24382
= 24383 1
s 55
= 373 208
refl 24385
law 24387
subst 24386 55 1 2506 24388
= 24383 208
add0 55
law 24391
refl 24381
law 24393
subst 24390 24380 55 24392 24394
subst 24384 24385 208 24389 24395
addS 55 0
law 24397
subst 24379 24381 208 24396 24398
mulS 51 1
law 24400
subst 24376 24377 208 24399 24401
intro 24402
gen 24403
mp 24371 24374 24404
mp 57 24367 24405
intro 24406
= 5251 1
+ 24052 1
+ 4975 5
= 24410 1
= 24410 13
refl 24409
law 24413
subst 24412 24052 0 24056 24414
subst 24411 2 1 5018 24415
mulS 1 0
law 24417
subst 24408 24409 1 24416 24418
gen 24419
mp 54 24407 24420
intro 24421
* 0 208
= 24423 0
imp 49 24424
all 24425
* 0 0
= 24427 0
ind 49
mul0 0
law 24430
mp 24428 24429 24431
* 0 6
= 24433 1
+ 48 0
+ 3128 0
= 24436 1
add0 48
law 24438
subst 24437 48 0 2506 24439
mulS 0 1
law 24441
subst 24434 24435 0 24440 24442
intro 24443
gen 24444
mp 24426 24432 24445
mp 50 24422 24446
intro 24447
= 128 25
imp 24449 21041
= 143 8
imp 24451 10443
all 24452
spec 40 17 2506
spec 24453 5 24454
spec 24450 1 24455
= 150 1
= 11835 1
spec 14 5 3229
subst 24458 13 8 24459 2506
subst 24457 42 8 24460 11870
mp 36 24456 24461
intro 24462
gen 24463
gen 24464
gen 24465
mp 47 24448 24466
intro 24467
+ 17 208
= 24469 8568
imp 24470 37
imp 38 24471
all 24472
= 3236 3234
imp 24474 119
ind 38
subst 24021 3234 1 3240 2506
subst 1454 3236 1 24477 3772
intro 24478
mp 24475 24476 24479
= 23350 9
inj 25 8
law 24482
+ 127 6
= 24484 1
subst 24485 8568 9 23122 2506
= 1 24484
addS 17 1
law 24488
refl 24469
law 24490
subst 24487 24469 23350 24489 24491
subst 23353 24469 9 24486 24492
mp 24481 24483 24493
mp 36 2506 24494
intro 24495
intro 24496
gen 24497
mp 24473 24480 24498
gen 24499
gen 24500
mp 41 24468 24501
intro 24502
+ 127 18
= 24504 1
+ 2134 5
= 24506 1
+ 12387 1
= 24508 17161
spec 16431 17 16432
spec 24509 1 24510
= 24506 13
spec 3203 5 3204
refl 19
law 24514
subst 24512 18 2398 24513 24515
subst 24507 7627 31 24511 24516
= 1 24506
+ 2134 1
= 24519 17160
spec 4250 5 4251
spec 24520 1 24521
subst 24518 19 20 24522 24515
subst 24505 19 31 24517 24523
gen 24524
gen 24525
gen 24526
mp 35 24503 24527
intro 24528
+ 17 13
+ 150 17
= 1 24531
spec 4250 1 4251
spec 16430 5 24533
refl 26
law 24535
subst 24532 26 24530 24534 24536
= 24504 128
refl 20
law 24539
subst 24538 8 13 5376 24540
subst 24505 24530 26 24537 24541
subst 24507 20 26 24542 24522
gen 24543
gen 24544
gen 24545
mp 30 24529 24546
intro 24547
+ 18 208
+ 17 8568
= 24549 24550
imp 21 24551
all 24552
+ 8 0
+ 5 3234
= 24554 24555
ind 21
+ 18 0
= 24558 1
= 1 3236
refl 3234
law 24561
subst 24560 3234 1 3240 24562
subst 8330 1 3234 24563 5021
add0 8
law 24565
subst 24559 8 24555 24564 24566
mp 24556 24557 24567
+ 2134 6
= 24569 1
s 19
s 24506
= 24572 1
s 20
s 24504
= 24575 1
+ 17 9
+ 127 8556
= 24578 128
refl 24577
law 24580
subst 24579 9 8568 23123 24581
= 1 24578
addS 17 8
law 24584
subst 24583 24577 24574 24585 24581
subst 24576 24577 24550 24582 24586
= 24572 208
refl 24571
law 24589
subst 24588 19 20 2506 24590
subst 24573 24574 24550 24587 24591
addS 18 1
law 24593
subst 24570 24571 24550 24592 24594
intro 24595
gen 24596
mp 24553 24568 24597
gen 24598
gen 24599
mp 24 24548 24600
intro 24601
= 8568 7604
imp 14 24603
all 24604
= 3234 2
ind 14
= 1 12329
refl 2
law 24609
subst 24608 2 1 5018 24610
subst 24019 1 2 24611 3240
mp 24606 24607 24612
spec 11 1 2506
spec 10 5 24614
subst 7606 7604 7548 24615 7612
subst 8578 8 13 2506 8580
subst 8567 7548 7604 24616 24617
subst 8571 9 7604 24618 23122
intro 24619
gen 24620
mp 24605 24613 24621
gen 24622
mp 16 24602 24623
intro 24624
+ 6 208
s 8568
= 24626 24627
imp 10 24628
all 24629
+ 208 0
= 24631 3235
ind 10
+ 6 0
= 24634 1
subst 23268 1 3234 24563 23290
add0 208
law 24637
subst 24635 208 3235 24636 24638
mp 24632 24633 24639
+ 183 6
= 24641 1
s 7
s 18871
= 24644 1
s 9
s 8556
= 24647 208
refl 24646
law 24649
subst 24648 9 8568 23123 24650
= 24644 208
refl 24643
law 24653
subst 24652 7 9 2506 24654
subst 24645 24646 24627 24651 24655
addS 6 1
law 24657
subst 24642 24643 24627 24656 24658
intro 24659
gen 24660
mp 24630 24640 24661
gen 24662
mp 12 24625 24663
intro 24664
+ 0 208
= 24666 208
imp 3 24667
all 24668
= 20884 0
ind 3
mp 24670 24671 20886
+ 0 6
= 24673 1
s 2
s 12329
= 24676 208
refl 24675
law 24678
subst 24677 2 1 2506 24679
addS 0 1
law 24681
subst 24674 24675 208 24680 24682
intro 24683
gen 24684
mp 24669 24672 24685
mp 4 24665 24686"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 12 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 2 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 * n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 + n2) = (n0 * n2)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, ((n0 * n4) = n1)) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 * n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n3)))))))) → ((n3 + n2) = (n0 * n2)))))))))) :=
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
