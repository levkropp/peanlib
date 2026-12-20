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
s 31
+ 133 2
= 134 107
imp 135 8
all 136
imp 137 8
+ 112 31
= 12 139
imp 140 8
all 141
imp 142 8
imp 143 8
imp 138 144
imp 145 8
imp 146 8
imp 101 147
imp 148 8
imp 149 8
imp 21 150
imp 151 8
imp 152 8
all 153
imp 154 8
imp 155 8
all 156
imp 157 8
= 4 2
imp 158 159
imp 132 160
all 161
all 162
all 163"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 0
= 17 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
= 160 0
imp 345 89
all 346
imp 347 89
v n7
= 59 349
imp 350 89
all 351
imp 352 89
= 59 112
imp 354 89
all 355
imp 356 89
= 1 51
imp 357 358
imp 353 359
all 360
s 6
+ 362 1
s 159
* 364 112
s 365
= 363 366
imp 367 89
all 368
imp 369 89
* 1 366
+ 371 6
= 127 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 361 379
imp 361 89
= 7 366
imp 382 89
all 383
imp 384 89
+ 371 5
= 127 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 385 391
imp 392 89
imp 381 393
imp 394 89
imp 380 395
imp 396 89
imp 280 397
imp 348 398
all 399
all 400
+ 234 1
= 402 331
imp 403 89
all 404
imp 405 89
+ 336 112
= 17 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 414 89
imp 401 415
imp 416 89
imp 417 89
imp 344 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 174
all 427
all 428
= 329 6
imp 430 89
all 431
imp 432 89
all 433
= 252 17
imp 435 89
all 436
imp 437 89
imp 438 89
imp 251 439
imp 440 89
imp 441 89
all 442
imp 443 89
all 444
all 445
imp 289 280
all 447
all 448
all 449
all 450
imp 280 89
all 452
imp 453 89
all 454
all 455
all 456
v n6
s 458
= 160 459
imp 460 89
all 461
imp 462 89
v n8
= 59 464
imp 465 89
all 466
imp 467 89
imp 468 359
all 469
imp 470 379
imp 470 89
imp 472 393
imp 473 89
imp 471 474
imp 475 89
imp 280 476
imp 463 477
all 478
all 479
s 211
* 481 5
s 482
= 402 483
imp 484 89
all 485
imp 486 89
* 1 483
+ 488 112
= 17 489
imp 490 89
all 491
imp 492 89
imp 493 89
imp 487 494
imp 495 89
imp 496 89
imp 480 497
imp 498 89
imp 499 89
imp 344 500
imp 501 89
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
= 160 349
imp 509 89
all 510
imp 511 89
v n9
= 59 513
imp 514 89
all 515
imp 516 89
imp 517 359
all 518
imp 519 379
imp 519 89
imp 521 393
imp 522 89
imp 520 523
imp 524 89
imp 280 525
imp 512 526
all 527
all 528
* 214 5
s 530
= 402 531
imp 532 89
all 533
imp 534 89
* 1 531
+ 536 112
= 17 537
imp 538 89
all 539
imp 540 89
imp 541 89
imp 535 542
imp 543 89
imp 544 89
imp 529 545
imp 546 89
imp 547 89
imp 344 548
imp 549 89
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
= 59 213
imp 557 89
all 558
imp 559 89
= 59 127
imp 561 89
all 562
imp 563 89
imp 564 358
imp 560 565
all 566
imp 567 177
imp 567 89
imp 569 104
imp 570 89
imp 568 571
imp 572 89
imp 573 89
imp 556 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 508 579
all 580
all 581
all 582
= 212 531
imp 584 89
all 585
imp 586 89
+ 536 127
= 17 588
imp 589 89
all 590
imp 591 89
imp 592 89
imp 587 593
imp 594 89
imp 595 89
imp 529 596
imp 597 89
imp 598 89
imp 344 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 556 104
imp 607 608
all 609
all 610
all 611
all 612
imp 512 477
all 614
all 615
imp 616 545
imp 617 89
imp 618 89
imp 344 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 616 596
imp 628 89
imp 629 89
imp 344 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
= 160 464
imp 639 89
all 640
imp 641 89
imp 642 526
all 643
all 644
+ 214 1
* 459 5
s 647
= 646 648
imp 649 89
all 650
imp 651 89
* 1 648
+ 653 213
= 17 654
imp 655 89
all 656
imp 657 89
imp 658 89
imp 652 659
imp 660 89
imp 661 89
imp 645 662
imp 663 89
imp 664 89
imp 344 665
imp 666 89
imp 667 89
all 668
imp 669 89
imp 670 89
all 671
imp 672 89
= 402 648
imp 674 89
all 675
imp 676 89
+ 653 112
= 17 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 89
imp 645 686
imp 687 89
imp 688 89
imp 344 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
= 17 1
imp 697 698
imp 673 699
= 160 513
imp 701 89
all 702
imp 703 89
v n10
= 59 705
imp 706 89
all 707
imp 708 89
imp 709 359
all 710
imp 711 379
imp 711 89
imp 713 393
imp 714 89
imp 712 715
imp 716 89
imp 280 717
imp 704 718
all 719
all 720
s 349
* 722 5
s 723
= 212 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 127
= 17 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 737 89
imp 721 738
imp 739 89
imp 740 89
imp 344 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
= 402 724
imp 750 89
all 751
imp 752 89
+ 729 112
= 17 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 753 759
imp 760 89
imp 761 89
imp 721 762
imp 763 89
imp 764 89
imp 344 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 773 104
imp 749 774
all 775
v n11
= 59 777
imp 778 89
all 779
imp 780 89
imp 781 359
all 782
imp 783 379
imp 783 89
imp 785 393
imp 786 89
imp 784 787
imp 788 89
imp 280 789
imp 512 790
all 791
all 792
imp 793 596
imp 794 89
imp 795 89
imp 344 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 793 545
imp 805 89
imp 806 89
imp 344 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 815 104
imp 804 816
all 817
all 818
hyp
spec 612 17 820
spec 819 17 821
spec 776 5 822
spec 700 1 823
mp 638 824 820
mp 627 825 820
intro 826
intro 827
gen 828
gen 829
gen 830
intro 831
= 160 722
imp 833 89
all 834
imp 835 89
imp 836 526
all 837
all 838
s 214
* 840 5
s 841
= 212 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 127
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 839 856
imp 857 89
imp 858 89
imp 344 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
= 402 842
imp 868 89
all 869
imp 870 89
+ 847 112
= 17 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 871 877
imp 878 89
imp 879 89
imp 839 880
imp 881 89
imp 882 89
imp 344 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 104
imp 867 892
all 893
all 894
imp 611 895
all 896
imp 348 477
all 898
all 899
= 212 331
imp 901 89
all 902
imp 903 89
+ 336 127
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
imp 912 89
imp 900 913
imp 914 89
imp 915 89
imp 344 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 900 415
imp 925 89
imp 926 89
imp 344 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 104
imp 924 936
all 937
all 938
ind 611
= 1 5
imp 348 526
all 942
all 943
imp 944 415
imp 945 89
imp 946 89
imp 344 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 174
spec 428 17 820
spec 956 1 957
mp 935 958 820
refl 1
law 960
subst 941 1 0 959 961
spec 956 5 957
mp 924 963 820
subst 698 0 1 962 964
intro 965
intro 966
gen 967
gen 968
mp 939 940 969
imp 642 718
all 971
all 972
imp 973 686
imp 974 89
imp 975 89
imp 344 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
= 59 458
imp 985 89
all 986
imp 987 89
imp 560 358
imp 988 989
all 990
= 17 176
imp 991 992
imp 991 89
imp 994 698
imp 995 89
imp 993 996
imp 997 89
imp 998 89
imp 984 999
imp 1000 89
imp 1001 89
all 1002
s 464
= 160 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 718
all 1009
all 1010
s 459
* 1012 5
s 1013
= 402 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 112
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
imp 1027 89
imp 1011 1028
imp 1029 89
imp 1030 89
imp 344 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 704 790
all 1040
all 1041
imp 1042 762
imp 1043 89
imp 1044 89
imp 344 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 988 358
imp 353 1054
all 1055
imp 1056 177
imp 1056 89
imp 1058 104
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
imp 1053 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1039 1068
imp 463 790
all 1070
all 1071
imp 1072 497
imp 1073 89
imp 1074 89
imp 344 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
v n12
= 59 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 359
all 1089
imp 1090 379
imp 1090 89
imp 1092 393
imp 1093 89
imp 1091 1094
imp 1095 89
imp 280 1096
imp 512 1097
all 1098
all 1099
imp 1100 545
imp 1101 89
imp 1102 89
imp 344 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 468 565
all 1112
imp 1113 177
imp 1113 89
imp 1115 104
imp 1116 89
imp 1114 1117
imp 1118 89
imp 1119 89
imp 1111 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1083 1125
all 1126
spec 582 112 820
spec 1127 17 1128
spec 1069 5 1129
mp 867 1130 820
imp 1056 992
imp 1058 698
imp 1133 89
imp 1132 1134
imp 1135 89
imp 1136 89
imp 1053 1137
imp 1138 89
imp 1139 89
all 1140
= 212 1014
imp 1142 89
all 1143
imp 1144 89
+ 1019 127
= 17 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 1153 89
imp 1011 1154
imp 1155 89
imp 1156 89
imp 344 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
s 513
= 160 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 790
all 1171
all 1172
s 722
* 1174 5
s 1175
= 402 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 112
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
imp 1173 1190
imp 1191 89
imp 1192 89
imp 344 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
= 160 705
imp 1202 89
all 1203
imp 1204 89
imp 1205 1097
all 1206
all 1207
* 1004 5
s 1209
= 402 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 112
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
imp 1223 89
imp 1208 1224
imp 1225 89
imp 1226 89
imp 344 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 353 358
imp 468 1236
all 1237
imp 1238 177
imp 1238 89
imp 1240 104
imp 1241 89
imp 1239 1242
imp 1243 89
imp 1244 89
imp 1235 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1201 1250
imp 463 1097
all 1252
all 1253
imp 1254 497
imp 1255 89
imp 1256 89
imp 344 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
v n13
= 59 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 359
all 1271
imp 1272 379
imp 1272 89
imp 1274 393
imp 1275 89
imp 1273 1276
imp 1277 89
imp 280 1278
imp 512 1279
all 1280
all 1281
imp 1282 545
imp 1283 89
imp 1284 89
imp 344 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 517 565
all 1294
imp 1295 177
imp 1295 89
imp 1297 104
imp 1298 89
imp 1296 1299
imp 1300 89
imp 1301 89
imp 1293 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1265 1307
all 1308
spec 582 127 820
spec 1309 112 1310
spec 1251 5 1311
mp 1165 1312 820
= 112 17
= 127 1
= 1 112
mp 1133 820 820
intro 1317
intro 1318
mp 1135 820 1319
intro 1320
dne 1321
mp 1058 1322 820
refl 17
law 1324
subst 1316 17 1 1323 1325
imp 1042 738
imp 1327 89
imp 1328 89
imp 344 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
= 646 1210
imp 1338 89
all 1339
imp 1340 89
+ 1215 213
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 1208 1350
imp 1351 89
imp 1352 89
imp 344 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1235 698
imp 1361 1362
= 160 777
imp 1364 89
all 1365
imp 1366 89
imp 1367 1279
all 1368
all 1369
* 1166 5
s 1371
= 212 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 127
= 17 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
imp 1385 89
imp 1370 1386
imp 1387 89
imp 1388 89
imp 344 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 402 1372
imp 1398 89
all 1399
imp 1400 89
+ 1377 112
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 1370 1410
imp 1411 89
imp 1412 89
imp 344 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 104
imp 1397 1422
all 1423
spec 1424 5 820
spec 1363 1 1425
mp 1337 1426 820
mp 1053 1427 820
subst 698 1 17 1326 1428
= 112 6
imp 1056 1430
= 112 5
imp 1058 1432
imp 1433 89
imp 1431 1434
mp 1433 820 820
intro 1436
intro 1437
mp 1435 820 1438
intro 1439
dne 1440
mp 1058 1441 820
subst 1315 5 17 1429 1442
mp 1314 820 1443
intro 1444
= 159 1
mp 1132 820 820
intro 1447
intro 1448
mp 1135 820 1449
intro 1450
dne 1451
mp 1056 1452 820
subst 1316 17 176 1453 1325
= 159 176
refl 6
law 1456
subst 1455 5 1 1428 1457
subst 1446 176 17 1454 1458
mp 1431 820 820
intro 1460
intro 1461
mp 1435 820 1462
intro 1463
dne 1464
mp 1056 1465 820
subst 1315 6 17 1459 1466
mp 1314 820 1467
intro 1468
mp 1058 1445 1469
intro 1470
dne 1471
intro 1472
mp 1136 820 820
intro 1474
intro 1475
mp 1138 820 1476
intro 1477
dne 1478
mp 1136 1473 1479
intro 1480
mp 1053 820 820
intro 1482
intro 1483
mp 1138 820 1484
intro 1485
dne 1486
mp 1053 1481 1487
intro 1488
mp 1139 1489 820
mp 1314 820 1490
intro 1491
gen 1492
mp 1141 1313 1493
intro 1494
dne 1495
intro 1496
mp 998 820 820
intro 1498
intro 1499
mp 1000 820 1500
intro 1501
dne 1502
mp 998 1497 1503
intro 1504
mp 984 820 820
intro 1506
intro 1507
mp 1000 820 1508
intro 1509
dne 1510
mp 984 1505 1511
intro 1512
mp 1001 1513 820
mp 37 820 1514
intro 1515
gen 1516
mp 1003 1131 1517
intro 1518
dne 1519
intro 1520
intro 1521
gen 1522
gen 1523
intro 1524
gen 1525
mp 897 970 1526
gen 1527
mp 613 832 1528
intro 1529
imp 1003 89
= 112 176
imp 1056 1532
= 112 1
imp 1058 1534
imp 1535 89
imp 1533 1536
imp 1537 89
imp 1538 89
imp 1053 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
* 214 17
s 1545
= 7 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 5
= 112 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1559 89
all 1560
= 213 273
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 271 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
all 1571
spec 456 5 820
spec 1572 1 1573
spec 454 112 1574
= 127 176
imp 1238 1576
imp 1240 1315
imp 1578 89
imp 1577 1579
imp 1580 89
imp 1581 89
imp 1235 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
spec 1585 1 820
= 127 337
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 335 1593
imp 1594 89
= 458 273
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 271 1600
imp 1601 89
= 458 372
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 370 1607
imp 1608 89
imp 711 1609
= 458 386
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 385 1615
imp 1616 89
imp 713 1617
imp 1618 89
imp 1610 1619
imp 1620 89
imp 1602 1621
imp 642 1622
all 1623
all 1624
= 160 648
imp 1626 89
all 1627
imp 1628 89
+ 653 17
= 127 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1629 1635
imp 1636 89
imp 1637 89
imp 1625 1638
imp 1639 89
imp 1640 89
imp 1595 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
spec 1051 17 820
* 51 17
s 1648
= 329 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 0
= 112 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
* 159 127
s 1663
= 7 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 5
= 213 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
* 364 127
s 1678
= 363 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 6
= 213 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 519 1692
= 7 1679
imp 1694 89
all 1695
imp 1696 89
+ 1684 5
= 213 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1697 1703
imp 1704 89
imp 521 1705
imp 1706 89
imp 1693 1707
imp 1708 89
imp 1677 1709
imp 512 1710
all 1711
all 1712
imp 1713 1560
imp 1714 89
imp 1715 89
imp 1662 1716
imp 1717 89
spec 1644 5 820
mp 1662 820 820
= 402 1004
imp 1721 89
all 1722
imp 1723 89
* 234 213
s 1725
= 7 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 5
= 458 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
imp 709 565
all 1740
s 234
* 1742 213
s 1743
= 363 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 6
= 458 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1741 1757
imp 1741 89
= 7 1744
imp 1760 89
all 1761
imp 1762 89
+ 1749 5
= 458 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1763 1769
imp 1770 89
imp 1759 1771
imp 1772 89
imp 1758 1773
imp 1774 89
imp 1739 1775
imp 1724 1776
* 159 458
s 1778
= 7 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 5
= 349 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
* 364 458
s 1793
= 363 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 6
= 349 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
imp 783 1807
= 7 1794
imp 1809 89
all 1810
imp 1811 89
+ 1799 5
= 349 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1819 89
imp 785 1820
imp 1821 89
imp 1808 1822
imp 1823 89
imp 1792 1824
imp 1170 1825
all 1826
spec 1827 5 820
spec 1777 1 1828
+ 349 1
= 1830 722
imp 1831 89
all 1832
imp 1833 89
= 402 464
imp 1835 89
all 1836
imp 1837 89
+ 464 1
= 1839 5
imp 1840 89
all 1841
imp 1842 89
= 402 5
imp 1844 89
all 1845
imp 1846 89
imp 1843 1847
imp 1838 1848
= 212 17
imp 1850 89
all 1851
imp 1852 89
= 212 5
imp 1854 89
all 1855
imp 1856 89
imp 108 1857
imp 1853 1858
all 1859
spec 125 6 820
spec 1860 458 1861
spec 1849 459 1862
mp 512 1863 820
spec 102 458 820
mp 1834 1864 1865
mp 836 1829 1866
mp 1677 1867 820
intro 1868
intro 1869
gen 1870
gen 1871
mp 1713 820 1872
mp 1559 1873 820
intro 1874
mp 1715 1720 1875
intro 1876
mp 1718 1719 1877
intro 1878
mp 1646 1647 1879
intro 1880
mp 1053 820 1881
* 840 17
s 1883
= 363 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 6
= 112 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
= 212 1884
imp 1898 89
all 1899
imp 1900 89
+ 1889 127
= 112 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1901 1907
imp 1908 89
* 1012 112
s 1910
= 646 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 213
= 127 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
= 7 1911
imp 1925 89
all 1926
imp 1927 89
+ 1916 5
= 127 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
imp 1936 1315
imp 1924 1937
* 1174 127
s 1939
= 160 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 17
= 213 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
= 7 1940
imp 1954 89
all 1955
imp 1956 89
+ 1945 5
= 213 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 1965 104
imp 1953 1966
all 1967
= 160 1726
imp 1969 89
all 1970
imp 1971 89
+ 1731 17
= 458 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 1739 104
imp 1980 1981
all 1982
all 1983
= 349 302
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 300 1989
imp 1990 89
= 349 314
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 313 1996
imp 1997 89
imp 1998 104
imp 1991 1999
all 2000
all 2001
all 2002
spec 327 17 820
spec 2003 5 2004
spec 1984 211 2005
spec 1968 112 2006
spec 1938 176 2007
mp 1909 2008 820
imp 1056 1897
= 7 1884
imp 2011 89
all 2012
imp 2013 89
+ 1889 5
= 112 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2021 89
imp 1058 2022
imp 2023 89
imp 2010 2024
= 646 214
imp 2026 89
all 2027
imp 2028 89
+ 459 1
= 2030 459
imp 2031 89
all 2032
imp 2033 89
* 459 112
s 2035
= 7 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 5
= 127 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
= 363 1911
imp 2050 89
all 2051
imp 2052 89
+ 1916 6
= 127 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 1238 2061
imp 1240 1936
imp 2063 89
imp 2062 2064
imp 2065 89
imp 2049 2066
imp 2034 2067
imp 836 1710
all 2069
spec 2070 127 820
spec 2068 1 2071
spec 92 211 820
mp 2029 2072 2073
mp 1559 2074 820
mp 2010 820 820
intro 2076
intro 2077
mp 2025 2075 2078
intro 2079
dne 2080
mp 1056 2081 820
mp 1897 2009 2082
intro 2083
mp 1533 820 2084
spec 1938 1 2007
mp 1909 2086 820
mp 2023 820 820
intro 2088
intro 2089
mp 2025 2075 2090
intro 2091
dne 2092
mp 1058 2093 820
mp 2022 2087 2094
intro 2095
mp 1535 2085 2096
intro 2097
mp 1538 1882 2098
intro 2099
mp 1541 1588 2100
intro 2101
mp 1587 820 2102
intro 2103
gen 2104
mp 1561 1575 2105
intro 2106
dne 2107
intro 2108
mp 496 820 820
intro 2110
intro 2111
mp 498 820 2112
intro 2113
dne 2114
mp 496 2109 2115
intro 2116
mp 480 820 820
intro 2118
intro 2119
mp 498 820 2120
intro 2121
dne 2122
mp 480 2117 2123
intro 2124
mp 499 820 820
intro 2126
intro 2127
mp 501 820 2128
intro 2129
dne 2130
mp 499 2125 2131
intro 2132
mp 344 820 820
intro 2134
intro 2135
mp 501 820 2136
intro 2137
dne 2138
mp 344 2133 2139
intro 2140
mp 502 2141 820
mp 1544 820 2142
intro 2143
gen 2144
mp 504 820 2145
intro 2146
dne 2147
mp 1531 820 2148
intro 2149
gen 2150
mp 507 820 2151
intro 2152
dne 2153
intro 2154
gen 2155
gen 2156
gen 2157
mp 583 1530 2158
intro 2159
imp 289 89
all 2161
* 296 1
+ 2163 5
= 2164 17
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 313 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
* 176 5
spec 445 2175 820
spec 2174 17 2176
imp 321 89
all 2178
imp 2179 89
spec 2178 1 820
= 2164 213
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 313 2186
imp 2187 89
imp 2188 321
* 159 213
s 2190
= 7 2191
imp 2192 89
all 2193
imp 2194 89
* 2191 1
+ 2196 5
= 2197 458
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
* 1 2191
+ 2205 5
= 458 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2195 2211
imp 2212 89
imp 2204 2213
all 2214
= 282 349
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 271 2220
imp 2221 89
= 349 273
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 271 2227
imp 2228 89
imp 2222 2229
all 2230
all 2231
spec 450 112 820
spec 2232 17 2233
spec 2215 5 2234
spec 2189 1 2235
mp 289 2236 820
mp 280 2181 2237
intro 2238
mp 2180 820 2239
intro 2240
gen 2241
mp 2162 2177 2242
intro 2243
dne 2244
gen 2245
gen 2246
gen 2247
mp 457 2160 2248
intro 2249
mp 271 820 820
intro 2251
intro 2252
mp 288 820 2253
intro 2254
dne 2255
mp 271 820 2256
mp 286 820 820
intro 2258
intro 2259
mp 288 820 2260
intro 2261
dne 2262
spec 304 1 820
= 213 1
* 296 5
+ 2266 17
= 2267 42
= 2163 301
spec 66 267 820
spec 2269 1 2270
refl 282
law 2272
subst 2268 281 272 2271 2273
= 1 2267
subst 2275 282 127 820 2273
subst 2265 282 273 2274 2276
mp 274 2264 2277
intro 2278
mp 306 820 2279
intro 2280
gen 2281
mp 285 2263 2282
intro 2283
dne 2284
mp 277 2257 2285
intro 2286
intro 2287
gen 2288
gen 2289
gen 2290
gen 2291
mp 451 2250 2292
intro 2293
= 252 159
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 251 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 444 2304
all 2305
= 7 159
imp 2307 89
all 2308
imp 2309 89
* 159 1
+ 2311 5
= 2312 0
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
ind 444
+ 58 0
= 2324 0
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 433 2329
imp 2330 89
spec 2320 0 820
spec 433 1 820
mp 433 820 2333
* 176 0
+ 2335 0
= 2336 0
spec 2326 0 820
* 6 0
+ 2339 0
= 2340 1
mul0 176
law 2342
add0 2335
law 2344
subst 2341 2335 0 2343 2345
mp 2337 2338 2346
intro 2347
mp 2328 2334 2348
intro 2349
mp 2331 2332 2350
intro 2351
mp 2322 2323 2352
= 7 211
imp 2354 89
all 2355
imp 2356 89
+ 222 5
= 2358 234
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2357 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
mp 438 820 820
intro 2369
intro 2370
mp 440 820 2371
intro 2372
dne 2373
= 7 214
imp 2375 89
all 2376
imp 2377 89
* 214 1
+ 2379 5
= 2380 211
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 6 234
imp 2391 89
+ 364 1
= 2393 211
imp 2394 89
all 2395
imp 2396 89
+ 222 159
= 2398 234
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2397 2403
imp 2404 89
spec 2388 6 820
= 160 211
imp 2407 89
all 2408
imp 2409 89
imp 1446 89
+ 1742 1
= 2412 5
imp 2413 89
all 2414
imp 2415 89
imp 2411 2416
imp 1847 2417
spec 198 6 820
spec 2418 234 2419
mp 2410 2420 820
mp 2392 2421 820
mp 2397 820 2422
+ 239 6
= 2424 159
spec 2400 1 820
+ 219 159
= 2427 1
s 252
+ 219 17
s 2430
= 2431 176
refl 2429
law 2433
subst 2432 252 17 820 2434
addS 239 5
law 2436
subst 2428 2429 159 2435 2437
mp 2425 2426 2438
intro 2439
mp 2402 2423 2440
intro 2441
mp 2405 2406 2442
intro 2443
mp 2390 820 2444
intro 2445
= 329 211
imp 2447 89
all 2448
imp 2449 89
+ 222 0
= 2451 234
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2450 2456
imp 2457 89
spec 2388 0 820
spec 433 112 820
mp 2450 820 2460
* 234 176
+ 2462 0
= 2463 159
spec 2453 176 820
* 211 6
+ 2466 0
= 2467 1
+ 239 234
+ 219 211
= 2470 1
+ 64 1
+ 64 159
= 2472 2473
= 1 211
= 1 159
subst 2476 6 234 820 1457
refl 234
law 2478
subst 2475 234 6 2477 2479
+ 58 6
refl 2481
law 2482
subst 2474 6 234 2480 2483
subst 2471 2424 159 2438 2484
mulS 234 1
law 2486
add0 2462
law 2488
subst 2468 2462 2469 2487 2489
subst 2468 2469 159 2485 2490
mp 2464 2465 2491
intro 2492
mp 2455 2461 2493
intro 2494
mp 2458 2459 2495
intro 2496
mp 2390 820 2497
intro 2498
mp 2392 2446 2499
intro 2500
dne 2501
mp 2390 820 2502
intro 2503
gen 2504
mp 437 2374 2505
intro 2506
dne 2507
intro 2508
mp 251 820 820
intro 2510
intro 2511
mp 440 820 2512
intro 2513
dne 2514
mp 251 2509 2515
mp 2368 820 2516
intro 2517
gen 2518
mp 443 820 2519
intro 2520
dne 2521
intro 2522
gen 2523
mp 2306 2353 2524
gen 2525
mp 446 2294 2526
intro 2527
imp 97 433
spec 166 0 820
spec 2529 1 2530
spec 97 1 820
mp 97 2531 2532
gen 2533
mp 434 2528 2534
intro 2535
= 5 0
= 17 0
= 212 1649
imp 2539 89
all 2540
imp 2541 89
+ 1654 127
= 112 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2542 2548
imp 2549 89
= 7 1649
imp 2551 89
all 2552
imp 2553 89
+ 1654 5
= 112 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 1534
imp 2550 2563
* 51 112
s 2565
= 160 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 17
= 127 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
= 7 2566
imp 2580 89
all 2581
imp 2582 89
+ 2571 5
= 127 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 104
imp 2579 2592
all 2593
= 458 302
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 300 2599
imp 2600 89
= 458 314
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 313 2606
imp 2607 89
imp 2608 104
imp 2601 2609
all 2610
all 2611
all 2612
spec 327 5 820
spec 2613 1 2614
spec 325 0 2615
spec 2594 17 2616
spec 2564 0 2617
mp 414 2618 820
mp 344 2619 820
intro 2620
mp 414 820 820
intro 2622
intro 2623
mp 416 820 2624
intro 2625
dne 2626
mp 414 2621 2627
intro 2628
mp 401 820 820
intro 2630
intro 2631
mp 416 820 2632
intro 2633
dne 2634
mp 401 2629 2635
intro 2636
mp 417 820 820
intro 2638
intro 2639
mp 419 820 2640
intro 2641
dne 2642
mp 417 2637 2643
intro 2644
mp 419 820 2136
intro 2646
dne 2647
mp 344 2645 2648
intro 2649
mp 420 2650 820
mp 2538 820 2651
intro 2652
gen 2653
mp 422 820 2654
intro 2655
dne 2656
mp 2537 820 2657
intro 2658
gen 2659
mp 425 820 2660
intro 2661
dne 2662
intro 2663
gen 2664
gen 2665
mp 429 2536 2666
intro 2667
+ 2163 17
= 2669 213
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 300 2674
imp 2675 89
* 211 213
s 2677
= 402 2678
imp 2679 89
all 2680
imp 2681 89
* 2678 1
+ 2683 112
= 2684 458
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
= 7 2678
imp 2692 89
all 2693
imp 2694 89
+ 2683 5
= 2696 458
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
imp 2703 698
imp 2691 2704
* 214 458
s 2706
= 160 2707
imp 2708 89
all 2709
imp 2710 89
* 2707 1
+ 2712 17
= 2713 349
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2711 2718
imp 2719 89
= 7 2707
imp 2721 89
all 2722
imp 2723 89
+ 2712 5
= 2725 349
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 2732 104
imp 2720 2733
all 2734
= 240 464
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 238 2740
imp 2741 89
= 252 464
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 251 2747
imp 2748 89
imp 2749 104
imp 2742 2750
all 2751
all 2752
spec 264 127 820
spec 2753 266 2754
spec 2735 5 2755
spec 2705 1 2756
* 1 2678
+ 2758 5
= 458 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2695 2764
imp 2765 89
imp 2766 2703
* 1779 1
+ 2768 5
= 2769 349
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 1783 2774
imp 2775 89
imp 1792 2776
all 2777
= 464 273
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 271 2783
imp 2784 89
= 282 464
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 271 2790
imp 2791 89
imp 2785 2792
all 2793
all 2794
spec 293 127 820
spec 2795 112 2796
spec 2778 17 2797
spec 2767 5 2798
mp 309 2799 820
mp 2676 2757 2800
spec 2767 1 2798
mp 321 2802 820
mp 2188 2801 2803
intro 2804
intro 2805
gen 2806
gen 2807
gen 2808
gen 2809
gen 2810
mp 328 2668 2811
intro 2812
mp 279 820 2253
intro 2814
dne 2815
mp 271 820 2816
mp 277 820 820
intro 2818
intro 2819
mp 279 820 2820
intro 2821
dne 2822
spec 2671 1 820
= 2267 1
= 1 213
refl 127
law 2827
subst 2826 127 273 820 2828
subst 2825 273 127 2829 2274
mp 283 2824 2830
intro 2831
mp 2673 820 2832
intro 2833
gen 2834
mp 276 2823 2835
intro 2836
dne 2837
mp 286 2817 2838
intro 2839
intro 2840
gen 2841
gen 2842
gen 2843
gen 2844
mp 294 2813 2845
intro 2846
imp 224 89
all 2848
= 220 2430
+ 1 127
+ 1 112
= 2851 2852
= 127 112
imp 2853 2854
+ 1 213
= 2856 13
= 213 5
imp 2857 2858
all 2859
spec 46 112 820
spec 2860 17 2861
spec 2855 219 2862
+ 1545 127
= 2864 1
= 458 1
+ 2379 112
+ 1545 112
= 2867 2868
= 1 17
= 8 112
imp 2871 89
all 2872
imp 2873 89
imp 2874 698
imp 121 2875
spec 202 5 820
spec 2876 1 2877
= 402 214
imp 2879 89
all 2880
imp 2881 89
= 212 459
imp 2883 89
all 2884
imp 2885 89
+ 530 112
= 2887 458
+ 2379 127
= 2889 458
imp 2890 187
imp 2888 2891
imp 2886 2892
= 646 722
imp 2894 89
all 2895
imp 2896 89
+ 647 127
= 2898 349
* 459 1
+ 2900 213
= 2901 349
imp 2902 187
imp 2899 2903
imp 2897 2904
all 2905
= 2030 1004
imp 2907 89
all 2908
imp 2909 89
+ 723 213
= 2911 464
* 722 1
+ 2913 17
= 2914 464
imp 2915 187
imp 2912 2916
imp 2910 2917
all 2918
all 2919
= 212 1166
imp 2921 89
all 2922
imp 2923 89
+ 1209 112
= 2925 513
* 1004 1
+ 2927 17
= 2928 513
imp 2929 187
imp 2926 2930
imp 2924 2931
all 2932
all 2933
all 2934
= 220 705
= 223 705
imp 2937 187
imp 2936 2938
imp 218 2939
all 2940
all 2941
all 2942
all 2943
spec 232 213 820
spec 2944 127 2945
spec 2935 17 2946
spec 2920 112 2947
spec 2906 1 2948
spec 2893 5 2949
mp 2882 2950 820
mp 224 2951 820
mp 221 2952 820
mp 108 2878 2953
= 646 459
imp 2955 89
all 2956
imp 2957 89
= 2864 458
= 2867 458
imp 2960 2874
imp 2959 2961
imp 2958 2962
= 2030 722
imp 2964 89
all 2965
imp 2966 89
+ 647 213
= 2968 349
+ 2900 127
= 2970 349
imp 2971 187
imp 2969 2972
imp 2967 2973
all 2974
+ 722 1
= 2976 1004
imp 2977 89
all 2978
imp 2979 89
+ 723 458
= 2981 464
imp 2982 2916
imp 2980 2983
all 2984
all 2985
spec 2935 112 2946
spec 2986 17 2987
spec 2975 5 2988
spec 2963 1 2989
mp 218 2990 820
mp 221 2991 820
mp 224 2992 820
mp 187 2954 2993
refl 5
law 2995
subst 2870 5 1 2994 2996
subst 941 1 5 2997 961
refl 2430
law 2999
subst 2869 5 1 2998 3000
= 1 2887
refl 223
law 3003
subst 3002 223 213 820 3004
subst 2866 223 2430 3001 3005
subst 2865 213 2430 3006 820
mp 2850 2863 3007
mp 1314 820 3008
intro 3009
gen 3010
mp 2849 820 3011
intro 3012
dne 3013
mp 37 820 3014
intro 3015
gen 3016
mp 243 820 3017
intro 3018
dne 3019
intro 3020
mp 256 820 820
intro 3022
intro 3023
mp 258 820 3024
intro 3025
dne 3026
mp 256 3021 3027
intro 3028
mp 258 820 2512
intro 3030
dne 3031
mp 251 3029 3032
intro 3033
mp 259 3034 820
intro 3035
mp 244 820 820
intro 3037
intro 3038
mp 246 820 3039
intro 3040
dne 3041
mp 244 3036 3042
intro 3043
mp 238 820 820
intro 3045
intro 3046
mp 246 820 3047
intro 3048
dne 3049
mp 238 3044 3050
intro 3051
mp 247 3052 820
intro 3053
intro 3054
gen 3055
gen 3056
gen 3057
gen 3058
mp 265 2847 3059
intro 3060
s 2864
+ 3062 1
= 3063 2864
imp 3064 89
all 3065
imp 3066 89
spec 172 220 820
+ 2887 1
= 3069 2864
imp 3070 89
all 3071
imp 3072 89
= 3063 2887
imp 3074 89
all 3075
imp 3076 89
+ 2035 213
s 3078
+ 3079 1
* 459 17
+ 3081 127
= 3080 3082
imp 3083 89
all 3084
imp 3085 89
+ 3082 1
= 3087 5
imp 3088 89
all 3089
imp 3090 89
= 3080 5
imp 3092 89
all 3093
imp 3094 89
imp 3091 3095
imp 3086 3096
* 722 127
+ 3098 458
s 3099
+ 3100 1
= 3101 17
imp 3102 89
all 3103
imp 3104 89
= 3101 5
imp 3106 89
all 3107
imp 3108 89
imp 108 3109
imp 3105 3110
all 3111
s 220
spec 125 3113 820
spec 3112 223 3114
spec 3097 220 3115
+ 1545 214
+ 3117 1
= 3118 2887
imp 3119 89
all 3120
imp 3121 89
= 3063 3117
imp 3123 89
all 3124
imp 3125 89
+ 2035 459
= 3080 3127
imp 3128 89
all 3129
imp 3130 89
+ 3127 1
= 3132 5
imp 3133 89
all 3134
imp 3135 89
imp 3136 3095
imp 3131 3137
spec 3112 2470 3114
spec 3138 223 3139
+ 1545 211
+ 3141 1
= 3142 3117
imp 3143 89
all 3144
imp 3145 89
= 3063 3141
imp 3147 89
all 3148
imp 3149 89
+ 2035 214
= 3080 3151
imp 3152 89
all 3153
imp 3154 89
+ 3151 1
= 3156 5
imp 3157 89
all 3158
imp 3159 89
imp 3160 3095
imp 3155 3161
+ 219 234
spec 3112 3163 3114
spec 3162 2470 3164
= 3113 3163
= 3062 1
imp 3167 3095
spec 110 3113 820
spec 3168 3163 3169
= 1 3141
addS 219 112
law 3172
refl 3163
law 3174
subst 3171 3163 3113 3173 3175
mp 3166 3170 3176
mp 3150 3165 3177
+ 1545 1
= 3179 1545
imp 3180 89
all 3181
imp 3182 89
+ 2035 1
= 3184 2035
imp 3185 89
all 3186
imp 3187 89
= 646 5
imp 3189 89
all 3190
imp 3191 89
+ 2035 5
= 3156 3193
imp 3194 89
all 3195
imp 3196 89
imp 3192 3197
imp 3188 3198
+ 3098 1
= 3200 3098
imp 3201 89
all 3202
imp 3203 89
+ 3098 17
+ 3205 1
+ 3098 5
= 3206 3207
imp 3208 89
all 3209
imp 3210 89
imp 108 3211
imp 3204 3212
all 3213
* 1004 213
+ 3215 1
= 3216 112
imp 3217 89
all 3218
imp 3219 89
+ 3215 17
+ 3221 1
= 3222 135
imp 3223 89
all 3224
imp 3225 89
imp 108 3226
imp 3220 3227
all 3228
all 3229
spec 144 219 820
spec 3230 219 3231
spec 3214 234 3232
spec 3199 211 3233
spec 92 219 820
mp 3183 3234 3235
mp 218 3236 820
mp 3146 3178 3237
mp 3126 3140 3238
+ 530 1
= 3240 2887
imp 3241 89
all 3242
imp 3243 89
= 3118 530
imp 3245 89
all 3246
imp 3247 89
= 3132 3081
imp 3249 89
all 3250
imp 3251 89
+ 3081 1
= 3253 5
imp 3254 89
all 3255
imp 3256 89
imp 3257 3136
imp 3252 3258
+ 3098 722
+ 3260 1
= 3261 17
imp 3262 89
all 3263
imp 3264 89
= 3261 5
imp 3266 89
all 3267
imp 3268 89
imp 108 3269
imp 3265 3270
all 3271
spec 125 2470 820
spec 3272 222 3273
spec 3259 223 3274
* 214 159
+ 3276 1
= 3277 530
imp 3278 89
all 3279
imp 3280 89
= 3118 3276
imp 3282 89
all 3283
imp 3284 89
* 459 234
= 3132 3286
imp 3287 89
all 3288
imp 3289 89
+ 3286 1
= 3291 5
imp 3292 89
all 3293
imp 3294 89
imp 3295 3136
imp 3290 3296
spec 3272 2466 3273
spec 3297 222 3298
= 2470 2466
= 3117 1
imp 3301 3136
spec 110 2470 820
spec 3302 2466 3303
= 1 3276
mulS 211 5
law 3306
refl 2466
law 3308
subst 3305 2466 2470 3307 3309
mp 3300 3304 3310
mp 3285 3299 3311
= 3291 647
imp 3313 89
all 3314
imp 3315 89
imp 1847 3316
imp 2034 3317
= 2976 722
imp 3319 89
all 3320
imp 3321 89
* 722 17
+ 3323 1
= 3324 723
imp 3325 89
all 3326
imp 3327 89
imp 108 3328
imp 3322 3329
all 3330
+ 1004 1
= 3332 112
imp 3333 89
all 3334
imp 3335 89
* 1004 17
+ 3337 1
= 3338 148
imp 3339 89
all 3340
imp 3341 89
imp 108 3342
imp 3336 3343
all 3344
all 3345
spec 157 211 820
spec 3346 211 3347
spec 3331 6 3348
spec 3318 1 3349
mp 2029 3350 2073
mp 195 3351 820
mp 3281 3312 3352
mp 3248 3275 3353
= 223 223
spec 3242 17 820
mp 3355 3356 3004
intro 3357
mp 3244 3354 3358
mp 3122 3239 3359
mp 3077 3116 3360
= 223 220
= 2887 1
imp 3363 3091
spec 110 223 820
spec 3364 220 3365
= 1 2864
refl 220
law 3368
subst 3367 220 213 820 3369
subst 3363 213 220 3370 820
mp 3362 3366 3371
mp 3073 3361 3372
mp 3067 3068 3373
intro 3374
imp 187 89
spec 209 1 820
spec 208 5 3377
mp 3376 3378 820
mp 195 3375 3379
intro 3380
dne 3381
intro 3382
intro 3383
intro 3384
gen 3385
gen 3386
gen 3387
gen 3388
gen 3389
gen 3390
mp 233 3061 3391
intro 3392
imp 941 89
spec 198 1 820
spec 197 5 3395
imp 121 89
imp 3397 2874
spec 189 5 820
spec 3398 1 3399
mp 183 3400 820
mp 187 3396 3401
imp 698 121
spec 110 5 820
spec 3403 1 3404
subst 941 1 5 820 961
mp 104 3405 3406
mp 108 820 3407
intro 3408
mp 3394 3402 3409
intro 3410
gen 3411
gen 3412
mp 210 3393 3413
intro 3414
= 160 17
imp 3416 89
all 3417
imp 3418 89
spec 172 5 820
= 402 17
imp 3421 89
all 3422
imp 3423 89
imp 108 1847
imp 3424 3425
spec 1860 1 1861
spec 3426 5 3427
imp 698 89
imp 3429 1847
imp 121 3430
spec 198 5 820
spec 3431 1 3432
mp 108 3433 820
mp 191 3434 820
mp 195 3428 3435
mp 187 3436 820
mp 3419 3420 3437
intro 3438
dne 3439
intro 3440
intro 3441
gen 3442
gen 3443
mp 203 3415 3444
intro 3445
spec 181 1 820
mp 175 3447 820
= 212 112
imp 3449 89
all 3450
imp 3451 89
spec 3450 1 820
+ 211 5
= 3454 1
= 1 133
refl 135
law 3457
subst 3456 135 17 820 3458
subst 1316 17 135 3459 1325
= 3454 128
subst 2870 5 176 820 2996
+ 51 2852
+ 112 176
+ 127 6
= 1 3465
= 3465 1
+ 112 329
+ 51 5
+ 127 3469
= 3470 1
+ 51 113
+ 127 5
+ 51 3473
= 3474 329
= 128 2851
spec 15 112 820
spec 3476 1 3477
refl 3472
law 3479
subst 3475 113 2852 3478 3480
+ 127 329
+ 51 128
= 3482 3483
+ 213 8
+ 213 1
+ 5 3486
= 3485 3487
all 3488
spec 34 112 820
spec 3489 51 3490
spec 3484 1 3491
subst 3471 3472 3463 3481 3492
= 3465 128
= 6 1
+ 1 51
spec 15 1 820
spec 14 51 3497
+ 5 51
= 1 3499
= 3499 1
+ 1 0
s 3502
+ 5 0
s 3504
= 3505 176
add0 1
law 3507
refl 3503
law 3509
subst 3506 3502 1 3508 3510
addS 1 0
law 3512
subst 3501 3503 176 3511 3513
refl 3496
law 3515
subst 3500 3496 176 3514 3516
subst 3495 3496 329 3498 3517
refl 3464
law 3519
subst 3494 176 329 3518 3520
subst 3467 3468 3463 3493 3521
subst 3466 3464 3463 3522 3520
+ 51 112
+ 3524 1
+ 51 127
+ 3526 5
= 3527 1
+ 3526 1
= 3529 3483
+ 3469 1
+ 51 8
= 3531 3532
all 3533
spec 23 51 820
spec 3534 112 3535
spec 3530 1 3536
subst 3528 3472 3463 3481 3537
= 3454 13
= 211 1
+ 112 51
spec 3476 51 3477
+ 127 51
= 1 3543
= 3543 1
+ 112 0
s 3546
+ 127 0
s 3548
= 3549 176
add0 112
law 3551
refl 3547
law 3553
subst 3550 3546 112 3552 3554
addS 112 0
law 3556
subst 3545 3547 234 3555 3557
refl 3541
law 3559
subst 3544 3541 234 3558 3560
subst 3540 3541 3524 3542 3561
refl 402
law 3563
subst 3539 234 3524 3562 3564
subst 3455 3525 3463 3538 3565
subst 3455 3463 3464 3523 3566
subst 3461 176 5 3462 3567
subst 3455 135 17 3460 3568
mp 3421 3453 3569
intro 3570
mp 3452 820 3571
intro 3572
gen 3573
mp 179 3448 3574
intro 3575
dne 3576
mp 3424 820 3577
intro 3578
= 112 113
subst 941 1 0 820 961
= 1 3546
+ 17 0
add0 17
law 3584
refl 3583
law 3586
subst 3582 3583 17 3585 3587
subst 3580 0 1 3581 3588
subst 1534 25 5 820 3589
mp 37 820 3590
intro 3591
dne 3592
mp 3424 820 3593
intro 3594
mp 175 3579 3595
intro 3596
dne 3597
mp 3424 820 3598
intro 3599
gen 3600
mp 107 820 3601
intro 3602
dne 3603
intro 3604
intro 3605
gen 3606
gen 3607
mp 199 3446 3608
intro 3609
imp 195 89
= 8 159
imp 3612 89
all 3613
imp 3614 89
imp 3611 3615
all 3616
imp 189 3617
all 3618
imp 97 89
= 8 0
imp 3621 89
all 3622
imp 3623 89
imp 3620 3624
all 3625
ind 189
mp 97 820 2532
intro 3628
dne 3629
intro 3630
gen 3631
mp 3626 3627 3632
= 25 234
imp 3634 89
all 3635
imp 3636 89
= 8 211
imp 3638 89
all 3639
imp 3640 89
spec 166 1 820
spec 165 17 3642
= 128 5
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
= 8 127
imp 3649 89
all 3650
imp 3651 89
imp 3648 3652
spec 3653 1 820
= 212 6
imp 3655 89
all 3656
imp 3657 89
imp 3647 3658
spec 166 17 820
spec 3659 1 3660
mp 121 3661 820
subst 1857 176 5 3462 3662
mp 3424 820 3663
intro 3664
mp 3397 3654 3665
mp 2874 3643 3666
subst 3641 176 5 3462 3667
mp 3637 820 3668
intro 3669
gen 3670
mp 179 3448 3671
intro 3672
dne 3673
mp 3615 820 3674
intro 3675
= 8 234
imp 3677 89
all 3678
imp 3679 89
spec 97 6 820
subst 3680 0 1 3581 3681
mp 3615 820 3682
intro 3683
mp 175 3676 3684
intro 3685
dne 3686
intro 3687
gen 3688
intro 3689
gen 3690
mp 3619 3633 3691
mp 190 3610 3692
intro 3693
= 176 0
imp 3695 89
= 6 176
imp 3697 89
all 3698
imp 3699 89
imp 3696 3700
imp 181 3701
all 3702
= 0 0
imp 3704 89
= 0 176
imp 3706 89
all 3707
imp 3708 89
imp 3705 3709
ind 181
refl 0
law 3712
mp 3704 820 3713
intro 3714
dne 3715
intro 3716
mp 3710 3711 3717
= 176 176
spec 3698 1 820
refl 176
law 3721
mp 3719 3720 3722
intro 3723
intro 3724
intro 3725
gen 3726
mp 3703 3718 3727
mp 182 3694 3728
intro 3729
nz 1
law 3731
+ 5 176
= 3733 3504
+ 1 6
= 3735 3502
= 6 0
imp 3736 3737
+ 1 159
= 3739 13
= 159 5
imp 3740 3741
all 3742
spec 46 176 820
spec 3743 0 3744
spec 3738 5 3745
+ 17 6
= 3747 1
+ 159 5
= 3749 1
= 1 3583
add0 5
law 3752
refl 3504
law 3754
subst 3751 3504 5 3753 3755
subst 3750 5 3504 3756 820
+ 51 13
= 1 3749
+ 51 17
+ 3760 5
= 3761 1
+ 51 18
= 3763 329
= 25 42
spec 15 5 820
spec 3765 1 3766
refl 3532
law 3768
subst 3764 8 13 3767 3769
+ 3760 1
+ 51 25
= 3771 3772
spec 3534 5 3535
spec 3773 1 3774
subst 3762 3532 3758 3770 3775
= 3749 13
spec 3765 51 3766
+ 17 51
= 1 3779
= 3779 1
s 3583
= 3782 176
refl 3505
law 3784
subst 3783 3504 5 3753 3785
addS 5 0
law 3787
subst 3781 3505 6 3786 3788
refl 3499
law 3790
subst 3780 3499 6 3789 3791
subst 1446 3499 3469 3778 3792
refl 7
law 3794
subst 3777 6 3469 3793 3795
subst 3750 3531 3758 3776 3796
subst 3759 7 3758 3797 3795
+ 5 329
+ 17 3469
= 3800 1
+ 17 329
= 3802 3772
+ 112 8
+ 5 113
= 3804 3805
all 3806
spec 34 5 820
spec 3807 51 3808
spec 3803 1 3809
subst 3801 3532 3758 3770 3810
= 3747 25
refl 3733
law 3813
subst 3812 176 329 3518 3814
subst 3748 3799 3758 3811 3815
subst 3748 3758 7 3798 3816
subst 3748 7 3504 3757 3817
mp 3734 3746 3818
mp 3695 3732 3819
mp 89 820 3820
intro 3821
gen 3822
mp 170 820 3823
intro 3824
dne 3825
intro 3826
gen 3827
mp 173 3730 3828
intro 3829
= 402 159
imp 3831 89
all 3832
imp 3833 89
spec 3832 1 820
+ 234 5
= 3836 176
= 1 135
refl 25
law 3839
subst 3838 25 5 820 3840
subst 2870 5 25 3841 2996
= 3836 1
+ 51 42
s 25
s 135
= 1 3846
= 3846 1
+ 42 51
+ 5 112
+ 3850 51
= 3851 1
+ 1 3760
= 3799 3532
spec 34 1 820
spec 33 51 3855
spec 3854 17 3856
+ 1 3779
+ 5 3541
= 3859 8
= 113 2852
spec 15 17 820
spec 3861 51 3862
refl 3858
law 3864
subst 3860 3779 3760 3863 3865
+ 3850 1
= 3867 3805
spec 23 1 820
spec 22 17 3869
spec 3868 51 3870
subst 3852 3858 3853 3866 3871
subst 3852 3853 3844 3857 3872
s 42
= 1 3851
+ 42 0
s 3876
+ 3850 0
s 3878
= 3879 176
add0 42
law 3881
refl 3877
law 3883
subst 3880 3876 42 3882 3884
addS 42 0
law 3886
subst 3852 3877 3874 3885 3887
refl 3849
law 3889
subst 3875 3849 3874 3888 3890
= 3846 176
spec 3861 1 3862
refl 3845
law 3894
subst 3892 25 42 3893 3895
subst 3848 3874 3849 3891 3896
subst 3848 3849 3844 3873 3897
subst 3847 3845 3844 3898 3895
+ 3524 5
= 3900 1
+ 51 135
= 3902 329
refl 3772
law 3904
subst 3903 25 42 3893 3905
= 3525 3472
spec 3534 17 3535
spec 3907 1 3908
subst 3901 3772 3844 3906 3909
= 3836 13
= 234 1
= 1 3541
= 3541 1
= 3547 176
refl 3782
law 3916
subst 3915 3583 17 3585 3917
addS 17 0
law 3919
subst 3914 3782 159 3918 3920
refl 3779
law 3922
subst 3913 3779 159 3921 3923
subst 3912 3779 3760 3863 3924
refl 160
law 3926
subst 3911 159 3760 3925 3927
subst 3843 3771 3844 3910 3928
subst 3843 3844 3845 3899 3929
subst 3837 25 5 3842 3930
mp 161 3835 3931
intro 3932
mp 3834 820 3933
intro 3934
gen 3935
mp 107 820 3936
intro 3937
dne 3938
intro 3939
gen 3940
gen 3941
mp 167 3830 3942
intro 3943
* 213 112
+ 3945 1
= 3946 146
imp 3947 89
all 3948
imp 3949 89
* 458 127
+ 3951 1
= 3952 3945
imp 3953 89
all 3954
imp 3955 89
* 5 112
* 127 1
+ 3957 3958
+ 3945 3959
= 3960 146
spec 3954 3959 820
* 17 127
+ 3963 64
+ 3951 3964
* 1 112
= 3965 3966
+ 213 5
+ 458 17
= 1 3969
refl 3968
law 3971
subst 3970 3968 127 820 3972
subst 2826 127 3968 3973 2828
* 3969 5
+ 3963 3975
+ 3951 3976
* 3969 1
= 3977 3978
= 1 3473
refl 113
law 3981
subst 3980 113 17 820 3982
subst 1316 17 113 3983 1325
= 3977 1
* 1 213
* 112 213
+ 3957 3987
+ 3986 3988
+ 64 3989
* 3968 113
* 3969 3473
= 1 3992
= 3992 1
+ 5 213
* 3995 2852
+ 17 458
+ 5 127
* 3997 3998
= 3999 1
+ 64 3957
+ 3986 3987
+ 4001 4002
* 5 17
+ 4004 3963
* 5 458
* 127 458
+ 4006 4007
+ 4005 4008
= 4009 1
+ 3957 4002
+ 64 4011
+ 3963 4008
+ 4004 4013
+ 4004 1
= 4014 4015
+ 4006 1
+ 3963 4017
+ 3963 1
+ 4006 4019
= 4018 4020
+ 3987 8
+ 3987 1
+ 5 4023
= 4022 4024
all 4025
spec 34 3957 820
spec 4026 3986 4027
spec 4021 3987 4028
refl 4012
law 4030
subst 4016 4011 3989 4029 4031
+ 4005 1
+ 4004 4019
= 4033 4034
* 17 112
+ 4036 5
+ 4037 1
+ 4036 8
= 4038 4039
all 4040
spec 23 64 820
spec 4041 3957 4042
spec 4035 4002 4043
subst 4010 4012 3990 4032 4044
* 5 2852
* 213 2852
+ 4046 4047
* 17 3998
* 458 3998
+ 4049 4050
= 4051 1
+ 4001 4047
+ 4005 4050
= 4054 4033
= 4050 1
* 213 1
+ 4057 3945
* 458 5
+ 4059 3951
= 4060 1
+ 3986 3945
+ 4006 3951
= 4063 4017
* 458 1
* 1 458
= 4065 4066
spec 66 213 820
spec 4067 112 4068
refl 4062
law 4070
subst 4064 3945 3987 4069 4071
+ 1 3951
= 4060 4073
spec 4067 1 4068
refl 4058
law 4076
subst 4074 4057 3986 4075 4077
subst 4061 4062 4002 4072 4078
* 458 8
+ 4059 4065
= 4080 4081
* 349 8
* 349 5
* 349 1
+ 4084 4085
= 4083 4086
all 4087
spec 74 213 820
spec 4088 1 4089
spec 4082 112 4090
subst 4056 4058 4002 4079 4091
refl 4053
law 4093
subst 4055 4047 4002 4092 4094
+ 1 4050
= 4051 4096
= 4049 1
+ 59 3957
+ 69 3963
+ 1 3963
= 4100 4101
* 1 17
= 70 4103
spec 66 5 820
spec 4104 1 4105
refl 4099
law 4107
subst 4102 59 64 4106 4108
* 112 8
* 112 1
+ 148 4111
= 4110 4112
all 4113
spec 74 5 820
spec 4114 1 4115
spec 72 112 4116
subst 4098 4099 4001 4109 4117
refl 4048
law 4119
subst 4097 4046 4001 4118 4120
subst 4052 4053 4003 4095 4121
* 3997 1
+ 70 4065
= 4123 4124
* 135 1
+ 4111 59
= 4126 4127
all 4128
spec 80 5 820
spec 4129 213 4130
spec 4125 2852 4131
subst 4000 4048 4003 4122 4132
subst 4000 4003 3990 4045 4133
* 3995 113
* 3997 3473
= 4136 4123
refl 4135
law 4138
subst 4137 113 2852 3478 4139
* 1 3473
= 3992 4141
+ 458 1
+ 1 458
= 4143 4144
spec 15 213 820
spec 4145 5 4146
refl 3991
law 4148
subst 4142 3968 3995 4147 4149
subst 3994 4135 3996 4140 4150
subst 3994 3996 3990 4134 4151
subst 3993 3991 3990 4152 4149
+ 3986 3957
+ 64 4154
+ 3987 4155
+ 4006 3963
+ 4004 4157
+ 4007 4158
= 4159 1
+ 3987 4154
+ 64 4161
+ 4007 4157
+ 4004 4163
= 4164 4015
= 4163 1
+ 3987 3957
+ 3986 4167
+ 4007 3963
+ 4006 4169
= 4170 4017
+ 4007 1
+ 1 4007
= 4172 4173
spec 15 3987 820
spec 4174 3957 4175
refl 4168
law 4177
subst 4171 4167 3988 4176 4178
+ 4007 4017
+ 4006 4172
= 4180 4181
* 213 349
+ 4183 8
+ 4183 1
+ 5 4185
= 4184 4186
all 4187
spec 34 3987 820
spec 4188 3986 4189
spec 4182 3957 4190
subst 4166 4168 3989 4179 4191
refl 4162
law 4193
subst 4165 4161 3989 4192 4194
+ 4007 4015
+ 4004 4172
= 4196 4197
spec 4188 64 4189
spec 4198 4154 4199
subst 4160 4162 3990 4195 4200
* 3968 1
+ 3957 4202
+ 3987 4203
+ 4007 3976
= 4205 4172
= 3976 1
+ 64 3986
+ 3957 4208
+ 4004 4006
+ 3963 4210
= 4211 1
+ 3957 3986
+ 64 4213
+ 3963 4006
+ 4004 4215
= 4216 4015
= 4019 4101
spec 15 3957 820
spec 4218 3986 4219
refl 4214
law 4221
subst 4217 4213 4154 4220 4222
+ 3963 4015
= 4224 4034
spec 4026 64 4027
spec 4225 3986 4226
subst 4212 4214 4155 4223 4227
= 3976 4019
= 3975 1
* 3995 1
* 3997 5
= 4232 1
+ 59 4057
+ 69 4059
= 4235 1
+ 64 4057
+ 4004 4059
= 4238 4015
refl 4237
law 4240
subst 4239 4057 3986 4075 4241
+ 1 4059
= 4235 4243
refl 4234
law 4245
subst 4244 59 64 4106 4246
subst 4236 4237 4208 4242 4247
spec 4125 1 4131
subst 4233 4234 4208 4248 4249
= 3975 64
refl 4202
law 4252
subst 4251 3968 3995 4147 4253
subst 4230 4231 4208 4250 4254
refl 4203
law 4256
subst 4229 4202 4208 4255 4257
subst 4207 4209 4155 4228 4258
refl 4204
law 4260
subst 4206 4203 4155 4259 4261
+ 1 3976
= 3977 4263
+ 3945 4203
refl 4265
law 4266
subst 4264 3945 3987 4069 4267
subst 3985 4204 4156 4262 4268
subst 3985 4156 3990 4201 4269
subst 3985 3990 3991 4153 4270
subst 3979 113 17 3984 4271
subst 3967 3968 127 3974 4272
mp 3961 3962 4273
intro 4274
mp 3956 820 4275
intro 4276
gen 4277
mp 116 820 4278
intro 4279
dne 4280
mp 3950 820 4281
intro 4282
gen 4283
mp 131 820 4284
intro 4285
dne 4286
intro 4287
intro 4288
gen 4289
gen 4290
gen 4291
gen 4292
mp 158 3944 4293
intro 4294
+ 213 112
+ 4296 1
= 4297 133
imp 4298 89
all 4299
imp 4300 89
+ 458 127
+ 4302 1
= 4303 4296
imp 4304 89
all 4305
imp 4306 89
+ 4296 8
= 4308 133
spec 4305 8 820
+ 4302 18
= 4311 2852
+ 3969 1
= 4311 4313
= 4311 1
+ 112 213
+ 5 4316
+ 1 4317
+ 3968 113
+ 3969 3473
= 1 4320
= 4320 1
+ 3995 2852
+ 3997 3998
= 4324 1
+ 1 4316
+ 5 4326
spec 3807 1 3808
spec 32 4316 4328
+ 213 2852
+ 5 4330
+ 458 3998
+ 17 4332
= 4333 25
= 4332 1
+ 1 4296
+ 5 4302
= 4337 8
spec 4145 112 4146
refl 4336
law 4340
subst 4338 4296 4316 4339 4341
+ 458 8
+ 5 4143
= 4343 4344
+ 349 8
+ 5 1830
= 4346 4347
all 4348
spec 34 213 820
spec 4349 1 4350
spec 4345 112 4351
subst 4335 4336 4326 4342 4352
refl 4331
law 4354
subst 4334 4330 4326 4353 4355
+ 3997 1
+ 17 4143
= 4357 4358
+ 135 1
= 4360 3804
all 4361
spec 23 5 820
spec 4362 213 4363
spec 4359 2852 4364
subst 4325 4331 4327 4356 4365
subst 4325 4327 4318 4329 4366
+ 3995 113
+ 3997 3473
= 4369 4357
refl 4368
law 4371
subst 4370 113 2852 3478 4372
+ 1 3473
= 4320 4374
refl 4319
law 4376
subst 4375 3968 3995 4147 4377
subst 4322 4368 4323 4373 4378
subst 4322 4323 4318 4367 4379
subst 4321 4319 4318 4380 4377
+ 4316 13
+ 127 458
+ 5 17
+ 4383 4384
= 4385 1
+ 1 3995
+ 112 4387
+ 5 3997
+ 127 4389
= 4390 1
+ 112 3995
+ 1 4392
+ 127 3997
+ 5 4394
= 4395 8
+ 127 25
+ 17 128
= 4397 4398
spec 3489 5 3490
spec 4399 213 4400
refl 4393
law 4402
subst 4396 4392 4317 4401 4403
+ 127 8
+ 5 128
= 4405 4406
spec 3489 1 3490
spec 4407 3995 4408
subst 4391 4393 4318 4404 4409
+ 213 13
+ 112 4411
+ 458 4384
+ 127 4413
= 4414 128
= 4413 1
+ 1 3968
+ 5 3969
= 4418 8
refl 4417
law 4420
subst 4419 3968 3995 4147 4421
spec 4345 5 4351
subst 4416 4417 4387 4422 4423
refl 4412
law 4425
subst 4415 4411 4387 4424 4426
+ 4383 1
+ 127 4143
= 4428 4429
+ 3968 1
= 4431 3485
all 4432
spec 23 112 820
spec 4433 213 4434
spec 4430 13 4435
subst 4386 4412 4388 4427 4436
subst 4386 4388 4318 4410 4437
+ 4316 8
+ 4383 18
= 4440 4428
refl 4439
law 4442
subst 4441 8 13 3767 4443
+ 1 18
= 4311 4445
refl 4308
law 4447
subst 4446 4296 4316 4339 4448
subst 4315 4439 4382 4444 4449
subst 4315 4382 4318 4438 4450
subst 4315 4318 4319 4381 4451
subst 4314 113 17 3984 4452
subst 4312 3968 127 3974 4453
mp 4309 4310 4454
intro 4455
mp 4307 820 4456
intro 4457
gen 4458
mp 116 820 4459
intro 4460
dne 4461
mp 4301 820 4462
intro 4463
gen 4464
mp 131 820 4465
intro 4466
dne 4467
intro 4468
intro 4469
gen 4470
gen 4471
gen 4472
gen 4473
mp 145 4295 4474
intro 4475
= 128 17
imp 4477 89
all 4478
imp 4479 89
= 3486 112
imp 4481 89
all 4482
imp 4483 89
= 4405 17
spec 4482 8 820
+ 213 18
= 4487 1
= 4487 13
= 1 127
+ 213 17
= 1 4491
refl 3473
law 4493
subst 4492 3473 112 820 4494
refl 112
law 4496
subst 4490 112 3473 4495 4497
+ 1 3998
+ 3473 1
+ 4491 5
= 1 4501
= 4501 1
+ 3998 1
+ 17 213
+ 4505 5
= 4506 1
+ 5 2851
spec 32 127 4328
+ 17 3968
= 4510 25
= 3486 2856
spec 15 127 820
spec 4512 1 4513
refl 4406
law 4515
subst 4511 128 2851 4514 4516
+ 4505 1
+ 17 3486
= 4518 4519
spec 4362 127 4363
spec 4520 1 4521
subst 4507 4406 4508 4517 4522
subst 4507 4508 4499 4509 4523
= 4501 13
spec 4512 5 4513
refl 4500
law 4527
subst 4525 3473 3998 4526 4528
subst 4503 4504 4499 4524 4529
subst 4502 4500 4499 4530 4528
+ 127 13
+ 213 4384
= 4533 1
+ 5 4491
= 4535 8
refl 4374
law 4537
subst 4536 3473 3998 4526 4538
all 4345
spec 34 127 820
spec 4540 1 4541
spec 3488 5 4542
subst 4534 4374 4499 4539 4543
= 4487 3486
refl 4405
law 4546
subst 4545 8 13 3767 4547
subst 4488 4532 4499 4544 4548
subst 4488 4499 4500 4531 4549
subst 4489 3473 112 4498 4550
subst 4488 113 17 3984 4551
mp 4485 4486 4552
intro 4553
mp 4484 820 4554
intro 4555
gen 4556
mp 116 820 4557
intro 4558
dne 4559
mp 4480 820 4560
intro 4561
gen 4562
mp 116 820 4563
intro 4564
dne 4565
intro 4566
intro 4567
gen 4568
gen 4569
gen 4570
mp 126 4476 4571
intro 4572
= 3504 1
spec 106 0 820
= 3583 1
subst 4576 5 1 820 3753
mp 4574 4575 4577
intro 4578
intro 4579
gen 4580
gen 4581
mp 111 4573 4582
intro 4583
= 3496 176
spec 100 51 820
= 1 6
subst 4587 176 329 3518 3722
subst 3501 329 176 4588 3498
mp 4585 4586 4589
intro 4590
gen 4591
mp 103 4584 4592
intro 4593
spec 95 1 820
spec 3 1 820
mp 3 4595 4596
intro 4597
gen 4598
mp 98 4594 4599
intro 4600
= 3502 1
spec 90 0 820
mp 4602 4603 3508
intro 4604
gen 4605
mp 93 4601 4606
intro 4607
* 69 176
* 5 176
* 17 4610
= 4609 4611
imp 84 4612
all 4613
* 59 0
* 1 0
* 5 4616
= 4615 4617
ind 84
* 69 0
= 4620 1
= 0 1
* 5 0
* 17 0
= 4624 70
= 1 4623
mul0 1
law 4627
refl 4616
law 4629
subst 4626 4616 0 4628 4630
refl 4623
law 4632
subst 4625 0 4616 4631 4633
= 1 4624
mul0 5
law 4636
subst 4635 4623 0 4637 4633
subst 4622 4623 4617 4634 4638
mul0 59
law 4640
subst 4621 0 4617 4639 4641
mp 4618 4619 4642
* 112 17
* 4644 6
= 4645 1
+ 82 69
* 4644 5
+ 4648 4644
= 4649 1
+ 83 69
* 112 69
+ 4652 4644
= 4653 1
+ 59 5
* 17 4655
+ 69 17
* 112 4657
= 4658 4111
* 17 6
= 1 4660
mulS 5 1
law 4662
refl 4610
law 4664
subst 4661 4610 4655 4663 4665
refl 4656
law 4667
subst 4659 4655 4610 4666 4668
= 1 4658
+ 69 1
* 112 4671
+ 4652 4111
= 4672 4673
* 127 8
* 127 5
+ 4676 3958
= 4675 4677
all 4678
spec 74 17 820
spec 4679 59 4680
spec 4674 5 4681
subst 4670 4656 4651 4682 4668
subst 4654 4656 4611 4669 4683
+ 1 4644
= 4649 4685
refl 4647
law 4687
subst 4686 82 83 820 4688
subst 4650 4651 4611 4684 4689
mulS 69 1
law 4691
subst 4646 4647 4611 4690 4692
intro 4693
gen 4694
mp 4614 4643 4695
gen 4696
gen 4697
mp 87 4608 4698
intro 4699
+ 112 17
* 4701 5
= 4702 1
* 1 18
* 5 4701
= 4705 1
+ 4103 64
+ 3957 4004
= 4708 1
+ 70 64
+ 148 4004
+ 148 1
= 4711 4712
spec 66 1 820
spec 65 5 4714
refl 4710
law 4716
subst 4713 64 59 4715 4717
+ 1 4004
= 4708 4719
spec 65 17 4714
refl 4707
law 4722
subst 4720 4103 70 4721 4723
subst 4709 4710 77 4718 4724
* 5 113
+ 3957 59
= 4726 4727
spec 74 1 820
spec 73 17 4729
spec 4728 5 4730
subst 4706 4707 77 4725 4731
* 4701 1
* 1 4701
= 4733 4734
spec 66 18 820
spec 4735 1 4736
subst 4703 4704 77 4732 4737
gen 4738
gen 4739
gen 4740
mp 81 4700 4741
intro 4742
* 17 3733
* 17 176
+ 69 4745
= 4744 4746
imp 72 4747
all 4748
* 5 3502
+ 59 4623
= 4750 4751
ind 72
* 17 3504
= 4754 1
= 69 1
+ 59 0
+ 69 0
= 4758 4671
refl 4757
law 4760
subst 4759 0 4623 4638 4761
= 1 4758
add0 59
law 4764
subst 4763 4757 59 4765 4761
subst 4756 4757 4751 4762 4766
= 4754 70
refl 4750
law 4769
subst 4768 3502 1 3508 4770
subst 4755 59 4751 4767 4771
mp 4752 4753 4772
* 112 3747
= 4774 1
* 17 9
s 18
* 112 4777
= 4778 1
+ 68 17
* 112 18
+ 4781 112
= 4782 1
+ 71 17
+ 4644 148
+ 4785 112
= 4786 1
+ 70 17
+ 69 4788
+ 148 112
+ 4644 4790
+ 4644 1
= 4791 4792
* 112 6
= 1 4794
mulS 17 1
law 4796
refl 4745
law 4798
subst 4795 4745 4788 4797 4799
refl 4789
law 4801
subst 4793 4788 4745 4800 4802
+ 4785 1
+ 4644 4712
= 4804 4805
* 127 112
+ 4807 5
+ 4808 1
+ 4807 8
= 4809 4810
all 4811
spec 23 69 820
spec 4812 70 4813
spec 4806 17 4814
subst 4787 4789 4746 4803 4815
= 4782 2852
refl 4780
law 4818
subst 4817 68 71 820 4819
subst 4783 4784 4746 4816 4820
mulS 17 8
law 4822
subst 4779 4780 4746 4821 4823
= 4774 4111
addS 5 1
law 4826
refl 4744
law 4828
subst 4825 3733 9 4827 4829
subst 4775 4776 4746 4824 4830
intro 4831
gen 4832
mp 4749 4773 4833
gen 4834
gen 4835
mp 75 4743 4836
intro 4837
= 4610 2175
imp 65 4839
all 4840
= 4616 48
ind 65
= 4623 1
* 0 5
= 1 4845
spec 49 1 820
refl 48
law 4848
subst 4846 48 0 4847 4849
subst 4844 0 48 4850 4628
mp 4842 4843 4851
= 4660 1
= 4657 1
+ 64 5
* 6 17
= 1 4856
spec 62 1 820
spec 61 5 4858
refl 2175
law 4860
subst 4857 2175 4855 4859 4861
= 4657 42
refl 4655
law 4864
subst 4863 59 64 820 4865
subst 4854 4855 2175 4862 4866
subst 4853 4655 2175 4867 4663
intro 4868
gen 4869
mp 4841 4852 4870
gen 4871
mp 67 4838 4872
intro 4873
* 6 176
+ 4610 176
= 4875 4876
imp 61 4877
all 4878
+ 4616 0
= 2335 4880
ind 61
= 2339 1
+ 4623 0
= 1 4884
add0 4616
law 4886
refl 4880
law 4888
subst 4885 4880 4616 4887 4889
subst 4622 4616 4880 4890 4631
subst 4883 0 4880 4891 2343
mp 4881 4882 4892
* 159 6
= 4894 1
* 159 5
+ 4896 159
= 4897 1
+ 60 6
+ 69 5
+ 4900 159
= 4901 1
+ 60 5
s 4903
+ 4900 17
s 4905
= 4906 1
+ 4655 1
s 4908
+ 4657 5
s 4910
= 4911 1
+ 4655 176
+ 4657 6
= 4914 3735
refl 4913
law 4916
subst 4915 4655 4610 4666 4917
= 1 4914
addS 4655 1
law 4920
subst 4919 4913 4909 4921 4917
subst 4912 4913 4876 4918 4922
= 4906 176
+ 4900 1
+ 4671 5
= 4925 4926
+ 4644 5
+ 4928 1
+ 4792 5
= 4929 4930
all 4931
spec 29 59 820
spec 4932 1 4933
spec 4927 5 4934
refl 4904
law 4936
subst 4924 4903 4908 4935 4937
subst 4907 4909 4876 4923 4938
addS 60 5
law 4940
subst 4902 4904 4876 4939 4941
= 4897 3739
subst 4943 58 60 820 2483
subst 4898 4899 4876 4942 4944
mulS 6 1
law 4946
subst 4895 2481 4876 4945 4947
intro 4948
gen 4949
mp 4879 4893 4950
gen 4951
mp 63 4874 4952
intro 4953
* 51 176
= 4955 176
imp 56 4956
all 4957
* 51 0
= 4959 0
ind 56
mul0 51
law 4962
mp 4960 4961 4963
* 51 6
= 4965 1
+ 55 51
+ 330 51
= 4968 1
+ 55 0
s 4970
+ 330 0
s 4972
= 4973 1
s 55
= 331 176
refl 4975
law 4977
subst 4976 55 1 820 4978
= 4973 176
add0 55
law 4981
refl 4971
law 4983
subst 4980 4970 55 4982 4984
subst 4974 4975 176 4979 4985
addS 55 0
law 4987
subst 4969 4971 176 4986 4988
mulS 51 1
law 4990
subst 4966 4967 176 4989 4991
intro 4992
gen 4993
mp 4958 4964 4994
mp 57 4954 4995
intro 4996
* 5 51
= 4998 1
+ 4616 1
+ 4623 5
= 5001 1
= 5001 13
refl 5000
law 5004
subst 5003 4616 0 4628 5005
subst 5002 2 1 4596 5006
mulS 1 0
law 5008
subst 4999 5000 1 5007 5009
gen 5010
mp 54 4997 5011
intro 5012
* 0 176
= 5014 0
imp 49 5015
all 5016
* 0 0
= 5018 0
ind 49
mul0 0
law 5021
mp 5019 5020 5022
* 0 6
= 5024 1
+ 48 0
+ 4845 0
= 5027 1
add0 48
law 5029
subst 5028 48 0 820 5030
mulS 0 1
law 5032
subst 5025 5026 0 5031 5033
intro 5034
gen 5035
mp 5017 5023 5036
mp 50 5013 5037
intro 5038
= 113 25
imp 5040 1314
= 128 8
= 127 5
imp 5042 5043
all 5044
spec 40 17 820
spec 5045 5 5046
spec 5041 1 5047
= 135 1
= 3850 1
spec 14 5 3497
subst 5050 13 8 5051 820
subst 5049 42 8 5052 3893
mp 36 5048 5053
intro 5054
gen 5055
gen 5056
gen 5057
mp 47 5039 5058
intro 5059
+ 17 176
= 5061 3733
imp 5062 37
imp 38 5063
all 5064
= 3504 3502
imp 5066 104
ind 38
subst 4576 3502 1 3508 820
subst 698 3504 1 5069 3756
intro 5070
mp 5067 5068 5071
= 3845 9
inj 25 8
law 5074
+ 112 6
= 5076 1
subst 5077 3733 9 4827 820
= 1 5076
addS 17 1
law 5080
refl 5061
law 5082
subst 5079 5061 3845 5081 5083
subst 3848 5061 9 5078 5084
mp 5073 5075 5085
mp 36 820 5086
intro 5087
intro 5088
gen 5089
mp 5065 5072 5090
gen 5091
gen 5092
mp 41 5060 5093
intro 5094
+ 112 18
= 5096 1
+ 4701 5
= 5098 1
+ 4384 1
+ 17 112
+ 5101 1
+ 17 113
= 5102 5103
spec 4362 17 4363
spec 5104 1 5105
= 5098 13
spec 3861 5 3862
refl 19
law 5109
subst 5107 18 4384 5108 5110
subst 5099 5100 31 5106 5111
= 1 5098
+ 4701 1
+ 112 25
= 5114 5115
= 4500 4405
all 5117
spec 23 17 820
spec 5118 5 5119
spec 5116 1 5120
subst 5113 19 20 5121 5110
subst 5097 19 31 5112 5122
gen 5123
gen 5124
gen 5125
mp 35 5095 5126
intro 5127
+ 17 13
+ 135 17
= 1 5130
spec 5118 1 5119
spec 4361 5 5132
refl 26
law 5134
subst 5131 26 5129 5133 5135
= 5096 113
refl 20
law 5138
subst 5137 8 13 3767 5139
subst 5097 5129 26 5136 5140
subst 5099 20 26 5141 5121
gen 5142
gen 5143
gen 5144
mp 30 5128 5145
intro 5146
+ 18 176
+ 17 3733
= 5148 5149
imp 21 5150
all 5151
+ 8 0
+ 5 3502
= 5153 5154
ind 21
+ 18 0
= 5157 1
= 18 25
= 1 3504
refl 3502
law 5161
subst 5160 3502 1 3508 5162
refl 8
law 5164
subst 5159 1 3502 5163 5165
add0 8
law 5167
subst 5158 8 5154 5166 5168
mp 5155 5156 5169
+ 4701 6
= 5171 1
s 19
s 5098
= 5174 1
s 20
s 5096
= 5177 1
+ 17 9
+ 112 4777
= 5180 113
= 1 3747
subst 5182 3733 9 4827 3814
refl 5179
law 5184
subst 5181 9 3733 5183 5185
= 1 5180
addS 17 8
law 5188
subst 5187 5179 5176 5189 5185
subst 5178 5179 5149 5186 5190
= 5174 176
refl 5173
law 5193
subst 5192 19 20 820 5194
subst 5175 5176 5149 5191 5195
addS 18 1
law 5197
subst 5172 5173 5149 5196 5198
intro 5199
gen 5200
mp 5152 5170 5201
gen 5202
gen 5203
mp 24 5147 5204
intro 5205
+ 176 5
= 3733 5207
imp 14 5208
all 5209
= 3502 2
ind 14
+ 0 5
= 1 5213
refl 2
law 5215
subst 5214 2 1 4596 5216
subst 4574 1 2 5217 3508
mp 5211 5212 5218
= 4777 1
s 13
+ 6 17
= 1 5222
spec 11 1 820
spec 10 5 5224
refl 5207
law 5226
subst 5223 5207 5221 5225 5227
= 4777 176
refl 9
law 5230
subst 5229 8 13 820 5231
subst 5220 5221 5207 5228 5232
subst 3748 9 5207 5233 4827
intro 5234
gen 5235
mp 5210 5219 5236
gen 5237
mp 16 5206 5238
intro 5239
+ 6 176
s 3733
= 5241 5242
imp 10 5243
all 5244
+ 176 0
= 5246 3503
ind 10
+ 6 0
= 5249 1
subst 3697 1 3502 5163 3722
add0 176
law 5252
subst 5250 176 3503 5251 5253
mp 5247 5248 5254
+ 159 6
= 5256 1
s 7
s 3749
= 5259 1
s 9
s 4777
= 5262 176
refl 5261
law 5264
subst 5263 9 3733 5183 5265
= 5259 176
refl 5258
law 5268
subst 5267 7 9 820 5269
subst 5260 5261 5242 5266 5270
addS 6 1
law 5272
subst 5257 5258 5242 5271 5273
intro 5274
gen 5275
mp 5245 5255 5276
gen 5277
mp 12 5240 5278
intro 5279
+ 0 176
= 5281 176
imp 3 5282
all 5283
+ 0 0
= 5285 0
ind 3
add0 0
law 5288
mp 5286 5287 5289
+ 0 6
= 5291 1
s 2
s 5213
= 5294 176
refl 5293
law 5296
subst 5295 2 1 820 5297
addS 0 1
law 5299
subst 5292 5293 176 5298 5300
intro 5301
gen 5302
mp 5284 5290 5303
mp 4 5280 5304"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = n2)))))) :=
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
