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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
v n3
s 23
+ 24 3
v n4
s 26
* 27 5
s 28
= 25 29
imp 30 9
all 31
imp 32 9
* 3 29
+ 34 23
= 13 35
imp 36 9
all 37
imp 38 9
imp 39 9
imp 33 40
imp 41 9
s 5
+ 43 3
v n5
= 44 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 3
* 24 26
s 52
= 51 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 13
= 45 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
s 45
* 67 5
s 68
= 25 69
imp 70 9
all 71
imp 72 9
* 3 69
+ 74 23
= 13 75
imp 76 9
all 77
imp 78 9
imp 79 9
imp 73 80
imp 81 9
v n6
= 44 83
imp 84 9
all 85
imp 86 9
v n15
* 67 88
s 89
= 51 90
imp 91 9
all 92
imp 93 9
v n16
* 3 90
+ 96 13
= 95 97
imp 98 9
all 99
imp 100 9
imp 101 9
imp 94 102
imp 103 9
v n10
s 105
* 106 88
s 107
= 44 108
imp 109 9
all 110
imp 111 9
* 3 108
+ 113 5
= 95 114
imp 115 9
all 116
imp 117 9
imp 118 9
imp 112 119
imp 120 9
+ 5 13
= 122 3
imp 123 9
+ 3 13
= 125 5
imp 124 126
imp 127 9
imp 121 128
imp 129 9
imp 130 9
imp 104 131
imp 132 9
imp 133 9
all 134
imp 135 9
imp 136 9
all 137
imp 138 9
* 13 5
s 140
+ 141 3
s 24
* 143 26
s 144
= 142 145
imp 146 9
all 147
imp 148 9
* 3 145
+ 150 140
= 45 151
imp 152 9
all 153
imp 154 9
imp 155 9
imp 149 156
imp 157 9
imp 158 9
imp 139 159
imp 160 9
imp 161 9
imp 66 162
imp 163 9
imp 164 9
all 165
imp 166 9
imp 167 9
all 168
imp 169 9
imp 87 170
all 171
imp 172 9
imp 82 173
imp 174 9
imp 175 9
imp 22 176
imp 177 9
imp 178 9
all 179
imp 180 9
imp 181 9
all 182
imp 183 9
imp 184 159
imp 185 9
imp 186 9
imp 66 187
imp 188 9
imp 189 9
all 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 49 195
all 196
imp 197 9
imp 42 198
imp 199 9
imp 200 9
imp 22 201
imp 202 9
imp 203 9
all 204
imp 205 9
imp 206 9
all 207
imp 208 9
= 3 0
imp 210 9
= 25 45
imp 212 9
all 213
imp 214 9
= 51 45
imp 216 9
all 217
imp 218 9
* 24 83
s 220
= 44 221
imp 222 9
all 223
imp 224 9
v n7
* 3 221
+ 227 5
= 226 228
imp 229 9
all 230
imp 231 9
imp 232 9
imp 225 233
imp 234 9
* 50 83
s 236
= 44 237
imp 238 9
all 239
imp 240 9
* 3 237
+ 242 5
= 226 243
imp 244 9
all 245
imp 246 9
imp 247 9
imp 241 248
imp 249 9
= 13 5
imp 250 251
imp 235 252
imp 219 253
imp 215 254
all 255
all 256
all 257
imp 211 258
imp 258 211
imp 260 9
imp 259 261
imp 262 9
imp 209 263
all 264
all 265
all 266
all 267"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
* 168 127
s 223
= 7 224
imp 225 89
all 226
imp 227 89
v n5
* 1 224
+ 230 5
= 229 231
imp 232 89
all 233
imp 234 89
imp 235 89
imp 228 236
imp 237 89
s 112
* 239 127
s 240
= 7 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 5
= 229 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
s 127
v n6
* 255 256
s 257
= 169 258
imp 259 89
all 260
imp 261 89
v n7
* 1 258
+ 264 17
= 263 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 262 270
imp 271 89
s 229
* 273 256
s 274
= 7 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 5
= 263 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
+ 5 0
= 289 1
imp 290 89
+ 1 0
= 292 5
imp 291 293
imp 294 89
imp 288 295
imp 296 89
imp 297 89
imp 272 298
imp 299 89
imp 300 89
all 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 254 306
imp 238 307
all 308
all 309
all 310
all 311
all 312
= 7 112
imp 314 89
all 315
imp 316 89
* 239 256
s 318
= 7 319
imp 320 89
all 321
imp 322 89
* 1 319
+ 324 5
= 263 325
imp 326 89
all 327
imp 328 89
imp 329 89
imp 323 330
imp 331 89
imp 332 295
imp 333 89
imp 334 89
imp 272 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 340 89
all 341
imp 342 89
imp 343 89
imp 317 344
imp 186 345
all 346
all 347
+ 239 1
= 349 127
imp 350 89
all 351
imp 352 89
= 169 127
imp 354 89
all 355
imp 356 89
* 239 229
s 358
= 7 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 5
= 256 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
* 168 229
s 373
= 7 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 5
= 256 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
imp 387 37
imp 372 388
imp 357 389
imp 353 390
all 391
all 392
all 393
imp 348 394
all 395
all 396
all 397
s 51
+ 399 1
* 51 5
s 401
= 400 402
imp 403 89
all 404
imp 405 89
* 1 402
+ 407 51
= 17 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 406 413
imp 414 89
= 7 0
imp 416 89
all 417
imp 418 89
= 169 241
imp 420 89
all 421
imp 422 89
+ 246 17
= 229 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
v n9
* 273 432
s 433
= 169 434
imp 435 89
all 436
imp 437 89
v n10
* 1 434
+ 440 17
= 439 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 438 446
imp 447 89
v n8
s 449
* 450 432
s 451
= 7 452
imp 453 89
all 454
imp 455 89
* 1 452
+ 457 5
= 439 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 456 463
imp 464 89
+ 5 17
= 466 1
imp 467 89
= 42 5
imp 468 469
imp 470 89
imp 465 471
imp 472 89
imp 473 89
imp 448 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
s 69
+ 483 1
s 239
* 485 127
s 486
= 484 487
imp 488 89
all 489
imp 490 89
* 1 487
+ 492 69
= 229 493
imp 494 89
all 495
imp 496 89
imp 497 89
imp 491 498
imp 499 89
imp 500 89
imp 482 501
imp 502 89
imp 503 89
imp 431 504
imp 505 89
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
imp 419 512
all 513
imp 514 89
imp 415 515
imp 516 89
imp 517 89
imp 415 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
all 526
all 527
all 528
+ 51 1
= 530 6
imp 531 89
all 532
imp 533 89
all 534
= 7 239
imp 536 89
all 537
imp 538 89
* 239 1
+ 540 5
= 541 17
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
imp 548 89
all 549
imp 550 89
all 551
all 552
* 168 112
s 554
= 7 555
imp 556 89
all 557
imp 558 89
* 555 1
+ 560 5
= 561 127
imp 562 89
all 563
imp 564 89
imp 565 89
imp 559 566
imp 567 89
* 1 555
+ 569 5
= 127 570
imp 571 89
all 572
imp 573 89
imp 574 89
imp 559 575
imp 576 89
imp 568 577
all 578
all 579
all 580
all 581
imp 577 89
all 583
imp 584 89
all 585
all 586
all 587
imp 106 201
imp 589 89
all 590
imp 591 89
all 592
all 593
imp 288 471
imp 595 89
imp 596 89
imp 272 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
all 608
all 609
all 610
all 611
= 530 17
imp 613 89
all 614
imp 615 89
= 530 5
imp 617 89
all 618
imp 619 89
= 530 69
imp 621 89
all 622
imp 623 89
imp 620 624
imp 616 625
all 626
all 627
* 112 1
= 629 17
imp 630 89
all 631
imp 632 89
= 629 69
imp 634 89
all 635
imp 636 89
imp 633 637
all 638
all 639
all 640
imp 173 108
all 642
all 643
= 25 69
imp 645 89
all 646
imp 647 89
imp 620 648
all 649
all 650
= 8 112
imp 652 89
all 653
imp 654 89
= 59 17
imp 656 89
all 657
imp 658 89
imp 655 659
imp 620 660
all 661
imp 121 89
imp 662 663
imp 664 89
imp 665 89
imp 620 666
imp 667 89
imp 668 89
all 669
imp 670 89
all 671
all 672
imp 620 197
all 674
* 5 5
* 5 676
s 677
= 58 678
imp 679 89
all 680
imp 681 89
imp 620 682
all 683
* 112 17
* 685 59
* 148 70
= 686 687
all 688
all 689
all 690
all 691
= 530 127
imp 693 89
all 694
imp 695 89
= 8 127
imp 697 89
all 698
imp 699 89
= 59 229
imp 701 89
all 702
imp 703 89
imp 700 704
imp 620 705
all 706
= 25 112
imp 708 89
all 709
imp 710 89
* 374 5
* 359 1
s 713
= 712 714
imp 715 89
all 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 219 721
imp 711 722
imp 707 723
imp 696 724
all 725
all 726
all 727
all 728
s 70
* 5 730
+ 731 1
* 17 732
s 733
* 483 730
= 734 735
all 736
all 737
all 738
= 59 112
imp 740 89
all 741
imp 742 89
imp 204 743
imp 620 744
all 745
* 6 127
s 747
* 748 1
* 241 17
s 750
= 749 751
imp 752 89
all 753
imp 754 89
imp 317 755
all 756
imp 757 89
all 758
imp 759 89
imp 746 760
imp 616 761
all 762
all 763
s 540
+ 685 5
* 765 766
+ 17 767
* 1 766
+ 769 17
* 770 239
+ 771 5
= 768 772
all 773
all 774
all 775
all 776
* 241 1
= 778 5
imp 779 89
all 780
imp 781 89
+ 229 5
= 783 424
imp 784 89
all 785
imp 786 89
imp 787 89
imp 423 788
imp 789 89
imp 782 790
imp 431 791
all 792
all 793
all 794
all 795
all 796
= 530 112
imp 798 89
all 799
imp 800 89
= 59 127
imp 802 89
all 803
imp 804 89
imp 655 805
imp 620 806
all 807
= 5 424
imp 809 89
all 810
imp 811 89
imp 812 89
imp 423 813
imp 814 89
= 169 229
imp 816 89
all 817
imp 818 89
* 168 256
s 820
= 7 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 5
= 263 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
= 112 827
imp 835 89
all 836
imp 837 89
imp 838 89
imp 825 839
imp 840 89
imp 834 841
imp 819 842
all 843
all 844
imp 845 89
imp 815 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 655 851
imp 808 852
imp 801 853
all 854
all 855
all 856
all 857
imp 577 700
all 859
all 860
all 861
all 862
+ 255 1
= 864 273
imp 865 89
all 866
imp 867 89
* 255 5
+ 869 112
= 870 229
* 255 1
+ 872 17
= 873 229
imp 874 204
imp 871 875
imp 868 876
all 877
all 878
all 879
all 880
all 881
all 882
= 169 239
imp 884 89
all 885
imp 886 89
+ 540 17
= 888 127
imp 889 89
all 890
imp 891 89
imp 892 89
imp 887 893
imp 894 89
= 541 127
imp 896 89
all 897
imp 898 89
imp 899 89
imp 539 900
imp 901 89
imp 902 104
imp 895 903
all 904
all 905
all 906
all 907
imp 577 568
all 909
all 910
all 911
all 912
imp 254 104
imp 431 914
all 915
all 916
all 917
all 918
all 919
= 128 5
imp 921 89
all 922
imp 923 89
= 112 231
imp 925 89
all 926
imp 927 89
imp 928 89
imp 228 929
imp 930 89
imp 834 931
imp 819 932
all 933
all 934
imp 935 89
all 936
imp 937 89
imp 924 938
imp 662 939
imp 620 940
all 941
all 942
all 943
all 944
s 869
= 349 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 112
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
= 169 256
imp 960 89
all 961
imp 962 89
* 168 263
s 964
= 7 965
imp 966 89
all 967
imp 968 89
* 1 965
+ 970 5
= 449 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 969 976
imp 977 89
imp 978 577
imp 963 979
all 980
all 981
imp 982 89
imp 959 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
all 991
all 992
all 993
all 994
* 273 5
s 996
= 864 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 127
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
= 7 256
imp 1011 89
all 1012
imp 1013 89
v n12
* 273 1015
s 1016
= 169 1017
imp 1018 89
all 1019
imp 1020 89
v n13
* 1 1017
+ 1023 17
= 1022 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1021 1029
imp 1030 89
v n11
s 1032
* 1033 1015
s 1034
= 7 1035
imp 1036 89
all 1037
imp 1038 89
* 1 1035
+ 1040 5
= 1022 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1039 1046
imp 1047 89
imp 1048 471
imp 1049 89
imp 1050 89
imp 1031 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 501
imp 1060 89
imp 1061 89
imp 431 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1014 1070
all 1071
imp 1072 89
imp 1010 1073
imp 1074 89
imp 1075 89
imp 415 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
* 273 263
s 1085
= 169 1086
imp 1087 89
all 1088
imp 1089 89
* 1 1086
+ 1091 17
= 449 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1090 1097
imp 1098 89
s 256
* 1100 263
s 1101
= 7 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 5
= 449 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 471
imp 1116 89
imp 1117 89
imp 1099 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
* 127 112
s 1127
+ 1128 1
s 273
* 1130 5
s 1131
= 1129 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 1127
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
= 7 1100
imp 1146 89
all 1147
imp 1148 89
imp 1149 1070
all 1150
imp 1151 89
imp 1145 1152
imp 1153 89
imp 1154 89
imp 415 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1126 1163
imp 1084 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
= 7 229
imp 1172 89
all 1173
imp 1174 89
* 273 1032
s 1176
= 169 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 17
= 1015 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
s 439
* 1191 1032
s 1192
= 7 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 5
= 1015 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 471
imp 1207 89
imp 1208 89
imp 1190 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 501
imp 1218 89
imp 1219 89
imp 431 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1175 1228
all 1229
imp 1230 89
imp 959 1231
imp 1232 89
imp 1233 89
imp 415 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
all 1245
all 1246
all 1247
all 1248
= 349 402
imp 1250 89
all 1251
imp 1252 89
+ 407 112
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1253 1259
imp 1260 89
* 273 439
s 1262
= 169 1263
imp 1264 89
all 1265
imp 1266 89
* 1 1263
+ 1268 17
= 1032 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1267 1274
imp 1275 89
s 432
* 1277 439
s 1278
= 7 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 5
= 1032 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
imp 1292 471
imp 1293 89
imp 1294 89
imp 1276 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 501
imp 1304 89
imp 1305 89
imp 431 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 419 1314
all 1315
imp 1316 89
imp 1261 1317
imp 1318 89
imp 1319 89
imp 415 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 1 51
imp 1328 1329
all 1330
all 1331
all 1332
all 1333
s 255
* 1335 5
s 1336
= 349 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 112
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
= 7 273
imp 1351 89
all 1352
imp 1353 89
imp 1354 1228
all 1355
imp 1356 89
imp 1350 1357
imp 1358 89
imp 1359 89
imp 415 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1100 5
s 1369
= 864 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 127
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
= 7 263
imp 1384 89
all 1385
imp 1386 89
* 273 1022
s 1388
= 169 1389
imp 1390 89
all 1391
imp 1392 89
v n14
* 1 1389
+ 1395 17
= 1394 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1393 1401
imp 1402 89
s 1015
* 1404 1022
s 1405
= 7 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 5
= 1394 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
imp 1419 471
imp 1420 89
imp 1421 89
imp 1403 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 501
imp 1431 89
imp 1432 89
imp 431 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1387 1441
all 1442
imp 1443 89
imp 1383 1444
imp 1445 89
imp 1446 89
imp 415 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
* 1100 449
s 1456
= 169 1457
imp 1458 89
all 1459
imp 1460 89
* 1 1457
+ 1462 17
= 432 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1461 1468
imp 1469 89
s 263
* 1471 449
s 1472
= 7 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 5
= 432 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
imp 1486 471
imp 1487 89
imp 1488 89
imp 1470 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
= 17 59
imp 1498 89
imp 1497 1499
imp 1500 89
imp 1501 89
imp 1455 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1368 1510
all 1511
all 1512
all 1513
all 1514
all 1515
= 59 0
imp 1517 89
= 5 0
imp 1519 89
imp 1518 1520
all 1521
all 1522
imp 1518 192
all 1524
all 1525
= 135 17
imp 1527 89
= 18 112
imp 1528 1529
imp 115 708
imp 1531 104
imp 1530 1532
all 1533
all 1534
all 1535
all 1536
+ 5 112
= 1538 1
imp 1539 89
+ 1 112
= 1541 5
imp 1540 1542
imp 1543 89
imp 1115 1544
imp 1545 89
imp 1546 89
imp 1099 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1126 104
imp 1555 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
imp 192 1518
imp 1520 1564
all 1565
all 1566
* 239 263
s 1568
= 169 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 17
= 449 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
imp 1115 295
imp 1583 89
imp 1584 89
imp 1582 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 317 1594
all 1595
imp 192 1596
imp 1596 192
imp 1598 89
imp 1597 1599
imp 1600 89
imp 1242 1601
all 1602
all 1603
all 1604
all 1605
all 1606
= 349 997
imp 1608 89
all 1609
imp 1610 89
+ 1002 112
= 17 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
* 273 1394
s 1620
= 169 1621
imp 1622 89
all 1623
imp 1624 89
v n15
* 1 1621
+ 1627 17
= 1626 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1625 1633
imp 1634 89
* 1191 1394
s 1636
= 7 1637
imp 1638 89
all 1639
imp 1640 89
* 1 1637
+ 1642 5
= 1626 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1641 1648
imp 1649 89
imp 1650 471
imp 1651 89
imp 1652 89
imp 1635 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 501
imp 1662 89
imp 1663 89
imp 431 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1014 1672
all 1673
imp 1674 89
imp 1619 1675
imp 1676 89
imp 1677 89
imp 415 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 501
imp 1687 89
imp 1688 89
imp 431 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 419 1697
all 1698
imp 1699 89
imp 1261 1700
imp 1701 89
imp 1702 89
imp 415 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 1329
all 1712
all 1713
all 1714
* 273 1626
s 1716
= 169 1717
imp 1718 89
all 1719
imp 1720 89
v n16
* 1 1717
+ 1723 17
= 1722 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1721 1729
imp 1730 89
* 1191 1626
s 1732
= 7 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 5
= 1722 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
imp 1746 471
imp 1747 89
imp 1748 89
imp 1731 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 501
imp 1758 89
imp 1759 89
imp 431 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1014 1768
all 1769
imp 1770 89
imp 1619 1771
imp 1772 89
imp 1773 89
imp 415 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 501
imp 1783 89
imp 1784 89
imp 431 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1354 1793
all 1794
imp 1795 89
imp 1350 1796
imp 1797 89
imp 1798 89
imp 415 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
v n17
* 273 1808
s 1809
= 169 1810
imp 1811 89
all 1812
imp 1813 89
v n18
* 1 1810
+ 1816 17
= 1815 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1814 1822
imp 1823 89
* 1191 1808
s 1825
= 7 1826
imp 1827 89
all 1828
imp 1829 89
* 1 1826
+ 1831 5
= 1815 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1830 1837
imp 1838 89
imp 1839 471
imp 1840 89
imp 1841 89
imp 1824 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 501
imp 1851 89
imp 1852 89
imp 431 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1014 1861
all 1862
imp 1863 89
imp 1619 1864
imp 1865 89
imp 1866 89
imp 415 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 501
imp 1876 89
imp 1877 89
imp 431 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1387 1886
all 1887
imp 1888 89
imp 1383 1889
imp 1890 89
imp 1891 89
imp 415 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
= 349 1370
imp 1901 89
all 1902
imp 1903 89
+ 1375 112
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1387 1070
all 1913
imp 1914 89
imp 1912 1915
imp 1916 89
imp 1917 89
imp 415 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 1499
imp 1927 89
imp 1928 89
imp 1900 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1807 1937
all 1938
all 1939
all 1940
all 1941
imp 1619 1073
imp 1943 89
imp 1944 89
imp 415 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 104
imp 1084 1954
all 1955
all 1956
all 1957
all 1958
all 1959
all 1960
imp 1175 1793
all 1962
imp 1963 89
imp 959 1964
imp 1965 89
imp 1966 89
imp 415 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
* 239 5
s 1976
= 530 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 0
= 17 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
= 7 127
imp 1991 89
all 1992
imp 1993 89
* 450 1032
s 1995
= 7 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 5
= 1015 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 471
imp 2010 89
imp 2011 89
imp 1190 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 501
imp 2021 89
imp 2022 89
imp 431 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 1994 2031
all 2032
imp 2033 89
imp 1990 2034
imp 2035 89
imp 2036 89
imp 415 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 317 2046
all 2047
imp 192 2048
imp 2048 192
imp 2050 89
imp 2049 2051
imp 2052 89
imp 1975 2053
all 2054
all 2055
all 2056
all 2057
* 255 263
s 2059
= 169 2060
imp 2061 89
all 2062
imp 2063 89
* 1 2060
+ 2065 17
= 449 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 2064 2071
imp 2072 89
= 7 1569
imp 2074 89
all 2075
imp 2076 89
+ 1574 5
= 449 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2077 2083
imp 2084 89
imp 2085 295
imp 2086 89
imp 2087 89
imp 2073 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 1994 2097
imp 186 2098
all 2099
all 2100
imp 192 2101
imp 1975 2102
all 2103
all 2104
all 2105
all 2106
imp 2101 192
imp 1975 2108
all 2109
all 2110
all 2111
all 2112
imp 294 104
imp 104 294
imp 2115 89
imp 2114 2116
imp 2117 89
all 2118
all 2119
imp 394 348
all 2121
all 2122
all 2123
= 349 229
imp 2125 89
all 2126
imp 2127 89
imp 834 37
imp 332 2129
imp 819 2130
imp 2128 2131
all 2132
all 2133
all 2134
imp 2135 192
imp 192 2135
hyp
* 255 449
s 2139
= 169 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 17
= 432 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
* 239 449
s 2154
= 7 2155
imp 2156 89
all 2157
imp 2158 89
* 1 2155
+ 2160 5
= 432 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2159 2166
imp 2167 89
imp 2168 295
imp 2169 89
imp 2170 89
imp 2153 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 317 2180
imp 186 2181
all 2182
all 2183
imp 978 37
imp 2085 2185
imp 357 2186
imp 353 2187
all 2188
all 2189
all 2190
imp 2184 2191
= 439 265
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 262 2197
imp 2198 89
= 439 325
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 323 2204
imp 2205 89
imp 2206 295
imp 2207 89
imp 2208 89
imp 2199 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 317 2218
imp 186 2219
all 2220
all 2221
= 432 365
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 363 2227
imp 2228 89
= 432 380
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 378 2234
imp 2235 89
imp 2236 37
imp 2229 2237
imp 357 2238
imp 353 2239
all 2240
all 2241
all 2242
imp 2222 2243
all 2244
spec 397 112 2138
spec 2245 17 2246
spec 2192 5 2247
* 273 1722
s 2249
= 169 2250
imp 2251 89
all 2252
imp 2253 89
* 1 2250
+ 2255 17
= 1808 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2254 2261
imp 2262 89
* 1191 1722
s 2264
= 7 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 5
= 1808 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 471
imp 2279 89
imp 2280 89
imp 2263 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 501
imp 2290 89
imp 2291 89
imp 431 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 1014 2300
all 2301
imp 2302 89
imp 1619 2303
imp 2304 89
imp 2305 89
imp 415 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 501
imp 2315 89
imp 2316 89
imp 431 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 1014 2325
all 2326
imp 2327 89
imp 1619 2328
imp 2329 89
imp 2330 89
imp 415 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 1175 2180
imp 186 2340
all 2341
all 2342
imp 192 2343
imp 2339 2344
imp 1175 1886
all 2346
imp 2347 89
imp 959 2348
imp 2349 89
imp 2350 89
imp 415 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
* 255 432
s 2360
= 169 2361
imp 2362 89
all 2363
imp 2364 89
* 1 2361
+ 2366 17
= 439 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2365 2372
imp 2373 89
* 239 432
s 2375
= 7 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 5
= 439 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
imp 2389 295
imp 2390 89
imp 2391 89
imp 2374 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 1994 2401
imp 186 2402
all 2403
all 2404
imp 192 2405
imp 2359 2406
all 2407
v n19
= 2409 1724
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 1721 2414
imp 2415 89
= 2409 1739
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 1737 2421
imp 2422 89
imp 2423 471
imp 2424 89
imp 2425 89
imp 2416 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 501
imp 2435 89
imp 2436 89
imp 431 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 1014 2445
all 2446
imp 2447 89
imp 1619 2448
imp 2449 89
imp 2450 89
imp 415 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 501
imp 2460 89
imp 2461 89
imp 431 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 1175 2470
all 2471
imp 2472 89
imp 959 2473
imp 2474 89
imp 2475 89
imp 415 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
= 1032 2066
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2064 2489
imp 2490 89
= 1032 2078
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2077 2496
imp 2497 89
imp 2498 295
imp 2499 89
imp 2500 89
imp 2491 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 1994 2510
imp 186 2511
all 2512
all 2513
imp 192 2514
imp 2484 2515
all 2516
all 2517
spec 2106 112 2138
spec 2518 17 2519
spec 2408 5 2520
spec 2345 1 2521
mp 1975 2522 2138
mp 192 2523 2138
mp 2101 2248 2524
intro 2525
mp 2137 2138 2526
imp 2343 192
imp 2339 2528
imp 2405 192
imp 2359 2530
all 2531
imp 2514 192
imp 2484 2533
all 2534
all 2535
spec 2112 112 2138
spec 2536 17 2537
spec 2532 5 2538
spec 2529 1 2539
mp 1975 2540 2138
imp 2191 2184
imp 2243 2222
all 2543
spec 2123 112 2138
spec 2544 17 2545
spec 2542 5 2546
mp 2135 2547 2138
mp 2101 2541 2548
intro 2549
mp 2136 2527 2550
intro 2551
intro 2552
gen 2553
gen 2554
gen 2555
gen 2556
intro 2557
= 112 17
= 864 112
imp 2560 89
all 2561
imp 2562 89
+ 273 1
= 2564 5
imp 2565 89
all 2566
imp 2567 89
= 127 1
imp 2569 89
imp 2568 2570
spec 189 112 2138
spec 2571 17 2572
mp 2563 2573 2138
= 169 319
imp 2575 89
all 2576
imp 2577 89
+ 324 17
= 263 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
= 864 229
imp 2587 89
all 2588
imp 2589 89
= 2564 256
imp 2591 89
all 2592
imp 2593 89
= 864 256
imp 2595 89
all 2596
imp 2597 89
= 7 1086
imp 2599 89
all 2600
imp 2601 89
+ 1091 5
= 449 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
= 7 2060
imp 2611 89
all 2612
imp 2613 89
+ 2065 5
= 449 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
= 127 112
imp 2622 2623
imp 2610 2624
imp 2598 2625
imp 2594 2626
+ 1100 1
= 2628 263
imp 2629 89
all 2630
imp 2631 89
= 169 263
imp 2633 89
all 2634
imp 2635 89
= 7 1457
imp 2637 89
all 2638
imp 2639 89
+ 1462 5
= 432 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
* 168 449
s 2649
= 7 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 5
= 432 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
= 229 5
imp 2663 2664
imp 2648 2665
imp 2636 2666
imp 2632 2667
all 2668
= 349 449
imp 2670 89
all 2671
imp 2672 89
= 169 449
imp 2674 89
all 2675
imp 2676 89
* 168 432
s 2678
= 7 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 5
= 439 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
imp 2692 37
imp 2389 2693
imp 2677 2694
imp 2673 2695
all 2696
all 2697
spec 2698 112 2138
spec 2669 17 2699
spec 2627 5 2700
= 113 229
imp 2702 89
all 2703
imp 2704 89
= 2564 127
imp 2706 89
all 2707
imp 2708 89
imp 924 2568
imp 2709 2710
= 2628 17
imp 2712 89
all 2713
imp 2714 89
= 2628 5
imp 2716 89
all 2717
imp 2718 89
imp 108 2719
imp 2715 2720
all 2721
spec 125 239 2138
spec 2722 17 2723
spec 2711 127 2724
mp 2563 2725 2138
= 113 239
imp 2727 89
all 2728
imp 2729 89
= 128 255
imp 2731 89
all 2732
imp 2733 89
= 864 5
imp 2735 89
all 2736
imp 2737 89
imp 2738 924
imp 2734 2739
+ 229 1
= 2741 17
imp 2742 89
all 2743
imp 2744 89
= 2741 5
imp 2746 89
all 2747
imp 2748 89
imp 108 2749
imp 2745 2750
all 2751
spec 125 17 2138
spec 2752 168 2753
spec 2740 127 2754
spec 102 17 2138
mp 2730 2755 2756
mp 2128 2757 2138
mp 2705 2726 2758
mp 2590 2701 2759
mp 2128 2760 2138
mp 272 2761 2138
= 1 17
+ 17 0
= 2764 1
imp 2765 89
= 292 17
imp 2766 2767
= 17 1
imp 2768 2769
imp 2769 2768
imp 2771 89
imp 2770 2772
imp 2773 89
spec 2119 5 2138
spec 2774 1 2775
mp 2114 2138 2138
intro 2777
intro 2778
mp 2117 2776 2779
intro 2780
dne 2781
mp 294 2782 2138
refl 5
law 2784
subst 2763 5 1 2783 2785
subst 2622 1 5 2786 2138
mp 2586 2762 2787
mp 2559 2574 2788
intro 2789
mp 294 2138 2138
intro 2791
intro 2792
mp 333 2138 2793
intro 2794
dne 2795
mp 294 2790 2796
intro 2797
mp 332 2138 2138
intro 2799
intro 2800
mp 333 2138 2801
intro 2802
dne 2803
mp 332 2798 2804
intro 2805
mp 334 2138 2138
intro 2807
intro 2808
mp 336 2138 2809
intro 2810
dne 2811
mp 334 2806 2812
intro 2813
mp 272 2138 2138
intro 2815
intro 2816
mp 336 2138 2817
intro 2818
dne 2819
mp 272 2814 2820
intro 2821
mp 337 2822 2138
mp 89 2138 2823
intro 2824
gen 2825
mp 339 2138 2826
intro 2827
dne 2828
mp 89 2138 2829
intro 2830
gen 2831
mp 342 2138 2832
intro 2833
dne 2834
intro 2835
intro 2836
intro 2837
gen 2838
gen 2839
intro 2840
gen 2841
gen 2842
gen 2843
mp 2124 2558 2844
intro 2845
add0 1
law 2847
= 1 289
mp 291 2138 2138
refl 292
law 2851
subst 2849 292 5 2850 2852
subst 2769 292 1 2848 2853
mp 104 2138 2854
intro 2855
= 1 2764
add0 5
law 2858
refl 289
law 2860
subst 2857 289 5 2859 2861
subst 2769 289 1 2138 2862
mp 104 2138 2863
intro 2864
mp 291 2856 2865
intro 2866
dne 2867
intro 2868
mp 2114 2138 2869
subst 2763 5 1 2138 2785
subst 290 1 5 2871 2848
intro 2872
intro 2873
mp 2115 2870 2874
intro 2875
gen 2876
gen 2877
mp 2120 2846 2878
intro 2879
* 450 1015
s 2881
= 7 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 5
= 1022 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 471
imp 2896 89
imp 2897 89
imp 1031 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 501
imp 2907 89
imp 2908 89
imp 431 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 1994 2917
all 2918
imp 2919 89
imp 1990 2920
imp 2921 89
imp 2922 89
imp 415 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 1994 2932
all 2933
imp 192 2934
imp 2934 192
imp 2936 89
imp 2935 2937
imp 2938 89
imp 2339 2939
* 450 1022
s 2941
= 7 2942
imp 2943 89
all 2944
imp 2945 89
* 1 2942
+ 2947 5
= 1394 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2946 2953
imp 2954 89
imp 2955 471
imp 2956 89
imp 2957 89
imp 1403 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 501
imp 2967 89
imp 2968 89
imp 431 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 1994 2977
all 2978
imp 2979 89
imp 1990 2980
imp 2981 89
imp 2982 89
imp 415 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 317 2992
all 2993
imp 192 2994
imp 2994 192
imp 2996 89
imp 2995 2997
imp 2998 89
imp 2359 2999
all 3000
= 1626 1183
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 1181 3006
imp 3007 89
= 1626 2002
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 2000 3013
imp 3014 89
imp 3015 471
imp 3016 89
imp 3017 89
imp 3008 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 501
imp 3027 89
imp 3028 89
imp 431 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 1994 3037
all 3038
imp 3039 89
imp 1990 3040
imp 3041 89
imp 3042 89
imp 415 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 317 3052
all 3053
imp 192 3054
imp 3054 192
imp 3056 89
imp 3055 3057
imp 3058 89
imp 2484 3059
all 3060
all 3061
spec 2057 112 2138
spec 3062 17 3063
spec 3001 5 3064
spec 2940 1 3065
mp 1975 3066 2138
mp 2050 2138 2138
intro 3068
intro 3069
mp 2052 3067 3070
intro 3071
dne 3072
= 0 0
imp 2622 295
imp 3075 89
imp 3076 89
imp 1582 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 219 3086
all 3087
imp 3074 89
imp 3089 3088
imp 3088 3089
imp 3091 89
imp 3090 3092
* 1277 1015
s 3094
= 7 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 5
= 1022 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
imp 3108 471
imp 3109 89
imp 3110 89
imp 1031 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 501
imp 3120 89
imp 3121 89
imp 431 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 1175 3130
all 3131
imp 3132 89
imp 959 3133
imp 3134 89
imp 3135 89
imp 415 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
= 169 2155
imp 3145 89
all 3146
imp 3147 89
+ 2160 17
= 432 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
* 273 449
s 3157
= 7 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 5
= 432 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 295
imp 3172 89
imp 3173 89
imp 3156 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 317 3183
all 3184
imp 192 3185
imp 3185 192
imp 3187 89
imp 3186 3188
imp 3189 89
imp 3144 3190
* 1191 1022
s 3192
= 7 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 5
= 1394 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 471
imp 3207 89
imp 3208 89
imp 1403 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 501
imp 3218 89
imp 3219 89
imp 431 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 1175 3228
all 3229
imp 3230 89
imp 959 3231
imp 3232 89
imp 3233 89
imp 415 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
= 169 2376
imp 3243 89
all 3244
imp 3245 89
+ 2381 17
= 439 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3246 3252
imp 3253 89
* 1100 432
s 3255
= 7 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 5
= 439 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
imp 3269 295
imp 3270 89
imp 3271 89
imp 3254 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 317 3281
all 3282
imp 192 3283
imp 3283 192
imp 3285 89
imp 3284 3286
imp 3287 89
imp 3242 3288
all 3289
imp 1175 1672
all 3291
imp 3292 89
imp 959 3293
imp 3294 89
imp 3295 89
imp 415 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
* 239 439
s 3305
= 169 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 17
= 1032 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
* 1100 439
s 3320
= 7 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 5
= 1032 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
imp 3334 295
imp 3335 89
imp 3336 89
imp 3319 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 317 3346
all 3347
imp 192 3348
imp 3348 192
imp 3350 89
imp 3349 3351
imp 3352 89
imp 3304 3353
all 3354
all 3355
= 1722 1183
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 1181 3361
imp 3362 89
= 1722 1199
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 1197 3368
imp 3369 89
imp 3370 471
imp 3371 89
imp 3372 89
imp 3363 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 501
imp 3382 89
imp 3383 89
imp 431 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 1175 3392
all 3393
imp 3394 89
imp 959 3395
imp 3396 89
imp 3397 89
imp 415 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
= 1015 1575
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 1573 3411
imp 3412 89
= 1015 1108
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 1106 3418
imp 3419 89
imp 3420 295
imp 3421 89
imp 3422 89
imp 3413 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 317 3432
all 3433
imp 192 3434
imp 3434 192
imp 3436 89
imp 3435 3437
imp 3438 89
imp 3406 3439
all 3440
all 3441
all 3442
spec 1606 127 2138
spec 3443 112 3444
spec 3356 1 3445
spec 3290 1 3446
spec 3191 0 3447
mp 2045 3448 2138
mp 3091 2138 2138
intro 3450
intro 3451
mp 3093 3449 3452
intro 3453
dne 3454
imp 1014 2401
imp 186 3456
all 3457
spec 3458 1 2138
spec 2341 5 3459
mp 219 3460 2138
mp 357 3461 2138
intro 3462
gen 3463
mp 3088 3455 3464
refl 0
law 3466
mp 3074 3465 3467
intro 3468
intro 3469
gen 3470
mp 2048 3073 3471
intro 3472
intro 3473
gen 3474
gen 3475
gen 3476
gen 3477
mp 2113 2880 3478
intro 3479
* 1277 1022
s 3481
= 7 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 5
= 1394 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
imp 3495 471
imp 3496 89
imp 3497 89
imp 1403 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 501
imp 3507 89
imp 3508 89
imp 431 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 1175 3517
all 3518
imp 3519 89
imp 959 3520
imp 3521 89
imp 3522 89
imp 415 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3304 89
all 3534
imp 3535 89
imp 1175 1768
all 3537
imp 3538 89
imp 959 3539
imp 3540 89
imp 3541 89
imp 415 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
all 3553
= 1808 1183
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 1181 3559
imp 3560 89
= 1808 1199
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 1197 3566
imp 3567 89
imp 3568 471
imp 3569 89
imp 3570 89
imp 3561 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 501
imp 3580 89
imp 3581 89
imp 431 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 1175 3590
all 3591
imp 3592 89
imp 959 3593
imp 3594 89
imp 3595 89
imp 415 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
all 3607
all 3608
spec 1248 229 2138
spec 3609 127 3610
spec 3554 1 3611
spec 3536 1 3612
= 169 3158
imp 3614 89
all 3615
imp 3616 89
+ 3163 17
= 432 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3617 3623
imp 3624 89
= 7 2140
imp 3626 89
all 3627
imp 3628 89
+ 2145 5
= 432 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3629 3635
imp 3636 89
imp 3637 295
imp 3638 89
imp 3639 89
imp 3625 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
= 349 17
imp 3650 89
all 3651
imp 3652 89
= 7 434
imp 3654 89
all 3655
imp 3656 89
+ 440 5
= 439 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3657 3663
imp 3664 89
imp 3665 295
imp 3666 89
imp 3667 89
imp 3254 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 317 3677
all 3678
imp 192 3679
imp 3679 192
imp 3681 89
imp 3680 3682
imp 1994 3346
all 3684
imp 192 3685
imp 3685 192
imp 3687 89
imp 3686 3688
imp 3689 89
imp 1686 3690
* 1033 1626
s 3692
= 7 3693
imp 3694 89
all 3695
imp 3696 89
* 1 3693
+ 3698 5
= 1722 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3697 3704
imp 3705 89
imp 3706 471
imp 3707 89
imp 3708 89
imp 1731 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 501
imp 3718 89
imp 3719 89
imp 431 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 1175 3728
all 3729
imp 3730 89
imp 959 3731
imp 3732 89
imp 3733 89
imp 415 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
* 239 1032
s 3743
= 169 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 17
= 1015 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
* 1471 1032
s 3758
= 7 3759
imp 3760 89
all 3761
imp 3762 89
* 1 3759
+ 3764 5
= 1015 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3763 3770
imp 3771 89
imp 3772 295
imp 3773 89
imp 3774 89
imp 3757 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 317 3784
all 3785
imp 192 3786
imp 3786 192
imp 3788 89
imp 3787 3789
imp 3790 89
imp 3742 3791
all 3792
imp 1175 2300
all 3794
imp 3795 89
imp 959 3796
imp 3797 89
imp 3798 89
imp 415 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
* 239 1015
s 3808
= 169 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 17
= 1022 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
* 1100 1015
s 3823
= 7 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 5
= 1022 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 295
imp 3838 89
imp 3839 89
imp 3822 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 317 3849
all 3850
imp 192 3851
imp 3851 192
imp 3853 89
imp 3852 3854
imp 3855 89
imp 3807 3856
all 3857
all 3858
= 1815 1183
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 1181 3864
imp 3865 89
= 1815 1199
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 1197 3871
imp 3872 89
imp 3873 471
imp 3874 89
imp 3875 89
imp 3866 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 501
imp 3885 89
imp 3886 89
imp 431 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 1175 3895
all 3896
imp 3897 89
imp 959 3898
imp 3899 89
imp 3900 89
imp 415 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
= 1394 1575
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 1573 3914
imp 3915 89
= 1394 1108
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 1106 3921
imp 3922 89
imp 3923 295
imp 3924 89
imp 3925 89
imp 3916 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 317 3935
all 3936
imp 192 3937
imp 3937 192
imp 3939 89
imp 3938 3940
imp 3941 89
imp 3909 3942
all 3943
all 3944
all 3945
spec 1606 256 2138
spec 3946 229 3947
spec 3859 5 3948
spec 3793 5 3949
spec 3691 1 3950
mp 3531 3951 2138
mp 3680 2138 2138
intro 3953
intro 3954
mp 3683 3952 3955
intro 3956
dne 3957
= 530 946
imp 3959 89
all 3960
imp 3961 89
+ 951 0
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
imp 3970 3520
imp 3971 89
imp 3972 89
imp 415 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
* 450 1394
s 3982
= 7 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 5
= 1626 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
imp 3996 471
imp 3997 89
imp 3998 89
imp 1635 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 501
imp 4008 89
imp 4009 89
imp 431 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 1994 4018
all 4019
imp 4020 89
imp 1990 4021
imp 4022 89
imp 4023 89
imp 415 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 1014 4033
= 112 0
imp 4035 89
all 4034
imp 4036 4037
imp 4037 4036
imp 4039 89
imp 4038 4040
* 1471 5
s 4042
= 2628 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 256
= 17 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
= 7 449
imp 4057 89
all 4058
imp 4059 89
* 273 1815
s 4061
= 169 4062
imp 4063 89
all 4064
imp 4065 89
* 1 4062
+ 4067 17
= 2409 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4066 4073
imp 4074 89
* 1191 1815
s 4076
= 7 4077
imp 4078 89
all 4079
imp 4080 89
* 1 4077
+ 4082 5
= 2409 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4081 4088
imp 4089 89
imp 4090 471
imp 4091 89
imp 4092 89
imp 4075 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 501
imp 4102 89
imp 4103 89
imp 431 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 1014 4112
all 4113
imp 4114 89
imp 1619 4115
imp 4116 89
imp 4117 89
imp 415 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 501
imp 4127 89
imp 4128 89
imp 431 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4060 4137
all 4138
imp 4139 89
imp 4056 4140
imp 4141 89
imp 4142 89
imp 415 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
* 450 5
s 4152
= 349 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 112
= 17 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
= 7 432
imp 4167 89
all 4168
imp 4169 89
* 273 2409
s 4171
= 169 4172
imp 4173 89
all 4174
imp 4175 89
v n20
* 1 4172
+ 4178 17
= 4177 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4176 4184
imp 4185 89
* 1191 2409
s 4187
= 7 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 5
= 4177 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
imp 4201 471
imp 4202 89
imp 4203 89
imp 4186 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 501
imp 4213 89
imp 4214 89
imp 431 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 1014 4223
all 4224
imp 4225 89
imp 1619 4226
imp 4227 89
imp 4228 89
imp 415 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 501
imp 4238 89
imp 4239 89
imp 431 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4170 4248
all 4249
imp 4250 89
imp 4166 4251
imp 4252 89
imp 4253 89
imp 415 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
* 450 1626
s 4263
= 7 4264
imp 4265 89
all 4266
imp 4267 89
* 1 4264
+ 4269 5
= 1722 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4268 4275
imp 4276 89
imp 4277 471
imp 4278 89
imp 4279 89
imp 1731 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 501
imp 4289 89
imp 4290 89
imp 431 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 1994 4299
all 4300
imp 4301 89
imp 1990 4302
imp 4303 89
imp 4304 89
imp 415 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 1387 4314
all 4315
imp 192 4316
imp 4316 192
imp 4318 89
imp 4317 4319
imp 4320 89
imp 4262 4321
* 273 4177
s 4323
= 169 4324
imp 4325 89
all 4326
imp 4327 89
v n21
* 1 4324
+ 4330 17
= 4329 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4328 4336
imp 4337 89
* 1191 4177
s 4339
= 7 4340
imp 4341 89
all 4342
imp 4343 89
* 1 4340
+ 4345 5
= 4329 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4344 4351
imp 4352 89
imp 4353 471
imp 4354 89
imp 4355 89
imp 4338 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 501
imp 4365 89
imp 4366 89
imp 431 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 1014 4375
all 4376
imp 4377 89
imp 1619 4378
imp 4379 89
imp 4380 89
imp 415 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 501
imp 4390 89
imp 4391 89
imp 431 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 1175 4400
all 4401
imp 4402 89
imp 959 4403
imp 4404 89
imp 4405 89
imp 415 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
* 450 1722
s 4415
= 7 4416
imp 4417 89
all 4418
imp 4419 89
* 1 4416
+ 4421 5
= 1808 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4420 4427
imp 4428 89
imp 4429 471
imp 4430 89
imp 4431 89
imp 2263 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 501
imp 4441 89
imp 4442 89
imp 431 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 1994 4451
all 4452
imp 4453 89
imp 1990 4454
imp 4455 89
imp 4456 89
imp 415 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 317 4466
all 4467
imp 192 4468
imp 4468 192
imp 4470 89
imp 4469 4471
imp 4472 89
imp 4414 4473
all 4474
v n22
= 4476 1724
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 1721 4481
imp 4482 89
= 4476 1739
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 1737 4488
imp 4489 89
imp 4490 471
imp 4491 89
imp 4492 89
imp 4483 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 501
imp 4502 89
imp 4503 89
imp 431 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 1014 4512
all 4513
imp 4514 89
imp 1619 4515
imp 4516 89
imp 4517 89
imp 415 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 501
imp 4527 89
imp 4528 89
imp 431 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 1175 4537
all 4538
imp 4539 89
imp 959 4540
imp 4541 89
imp 4542 89
imp 415 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
= 1815 2002
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 2000 4556
imp 4557 89
imp 4558 471
imp 4559 89
imp 4560 89
imp 3866 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 501
imp 4570 89
imp 4571 89
imp 431 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 1994 4580
all 4581
imp 4582 89
imp 1990 4583
imp 4584 89
imp 4585 89
imp 415 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 317 4595
all 4596
imp 192 4597
imp 4597 192
imp 4599 89
imp 4598 4600
imp 4601 89
imp 4551 4602
all 4603
all 4604
spec 2057 256 2138
spec 4605 229 4606
spec 4475 127 4607
spec 4322 112 4608
mp 4151 4609 2138
mp 4038 2138 2138
intro 4611
intro 4612
mp 4041 4610 4613
intro 4614
dne 4615
mp 4036 4616 2138
spec 4034 5 4617
mp 819 4618 2138
subst 1686 1 0 2138 2138
mp 3981 4619 4620
intro 4621
mp 192 3958 4622
spec 3678 17 4623
mp 3653 4624 2138
mp 3649 2138 4625
intro 4626
gen 4627
mp 3533 3613 4628
intro 4629
dne 4630
intro 4631
intro 4632
gen 4633
gen 4634
intro 4635
intro 4636
gen 4637
gen 4638
gen 4639
gen 4640
mp 2107 3480 4641
intro 4642
imp 539 2046
all 4644
imp 192 4645
imp 4645 192
imp 4647 89
imp 4646 4648
imp 4649 89
imp 1807 4650
all 4651
imp 2055 4652
all 4653
* 450 439
s 4655
= 7 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 5
= 1032 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
imp 4669 471
imp 4670 89
imp 4671 89
imp 1276 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 501
imp 4681 89
imp 4682 89
imp 431 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 1994 4691
all 4692
imp 4693 89
imp 1990 4694
imp 4695 89
imp 4696 89
imp 415 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 419 4706
all 4707
imp 192 4708
imp 4708 192
imp 4710 89
imp 4709 4711
imp 4712 89
imp 1711 4713
all 4714
ind 2055
spec 181 1 2138
= 169 0
imp 4718 89
all 4719
imp 4720 89
imp 97 186
imp 4721 4722
= 349 5
imp 4724 89
all 4725
imp 4726 89
imp 108 4727
imp 3653 4728
all 4729
spec 125 193 2138
spec 4730 0 4731
spec 4723 1 4732
mp 419 4733 2138
spec 97 1 2138
mp 97 4734 4735
mp 180 4717 4736
intro 4737
dne 4738
intro 4739
gen 4740
intro 4741
mp 4709 2138 4742
= 1 5
imp 419 1793
all 4745
imp 4746 89
imp 1261 4747
imp 4748 89
imp 4749 89
imp 415 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 1329
= 1808 1628
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 1625 4764
imp 4765 89
= 1808 1643
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 1641 4771
imp 4772 89
imp 4773 471
imp 4774 89
imp 4775 89
imp 4766 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 501
imp 4785 89
imp 4786 89
imp 431 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 1014 4795
all 4796
imp 4797 89
imp 1619 4798
imp 4799 89
imp 4800 89
imp 415 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 501
imp 4810 89
imp 4811 89
imp 431 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 419 4820
all 4821
imp 4822 89
imp 1261 4823
imp 4824 89
imp 4825 89
imp 415 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 1329
all 4835
spec 1714 17 2138
spec 4836 5 4837
spec 4759 1 4838
mp 1711 4839 2138
refl 1
law 4841
subst 4744 1 51 4840 4842
nz 0
law 4844
subst 192 51 1 4843 4845
intro 4846
mp 4710 4743 4847
intro 4848
intro 4849
gen 4850
mp 4715 4716 4851
= 349 1132
imp 4853 89
all 4854
imp 4855 89
+ 1137 112
= 17 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4856 4862
imp 4863 89
imp 1149 2325
all 4865
imp 4866 89
imp 4864 4867
imp 4868 89
imp 4869 89
imp 415 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
= 864 4043
imp 4879 89
all 4880
imp 4881 89
+ 4048 127
= 17 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4882 4888
imp 4889 89
imp 4890 4140
imp 4891 89
imp 4892 89
imp 415 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
= 349 4043
imp 4902 89
all 4903
imp 4904 89
+ 4048 112
= 17 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4905 4911
imp 4912 89
imp 4060 1441
all 4914
imp 4915 89
imp 4913 4916
imp 4917 89
imp 4918 89
imp 415 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 1499
imp 4928 89
imp 4929 89
imp 4901 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4878 4938
imp 1354 1886
all 4940
imp 4941 89
imp 1350 4942
imp 4943 89
imp 4944 89
imp 415 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 1387 4248
all 4954
imp 4955 89
imp 1383 4956
imp 4957 89
imp 4958 89
imp 415 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
* 1033 1394
s 4968
= 7 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 5
= 1626 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
imp 4982 471
imp 4983 89
imp 4984 89
imp 1635 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 501
imp 4994 89
imp 4995 89
imp 431 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 1387 5004
all 5005
imp 5006 89
imp 1912 5007
imp 5008 89
imp 5009 89
imp 415 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 1499
imp 5019 89
imp 5020 89
imp 4967 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 4953 5029
all 5030
imp 1354 2470
all 5032
imp 5033 89
imp 1350 5034
imp 5035 89
imp 5036 89
imp 415 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
= 4329 1817
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 1814 5050
imp 5051 89
= 4329 1832
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 1830 5057
imp 5058 89
imp 5059 471
imp 5060 89
imp 5061 89
imp 5052 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 501
imp 5071 89
imp 5072 89
imp 431 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 1014 5081
all 5082
imp 5083 89
imp 1619 5084
imp 5085 89
imp 5086 89
imp 415 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 501
imp 5096 89
imp 5097 89
imp 431 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 1387 5106
all 5107
imp 5108 89
imp 1383 5109
imp 5110 89
imp 5111 89
imp 415 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
= 1722 1024
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 1021 5125
imp 5126 89
= 1722 1041
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 1039 5132
imp 5133 89
imp 5134 471
imp 5135 89
imp 5136 89
imp 5127 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 501
imp 5146 89
imp 5147 89
imp 431 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 1387 5156
all 5157
imp 5158 89
imp 1912 5159
imp 5160 89
imp 5161 89
imp 415 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 1499
imp 5171 89
imp 5172 89
imp 5120 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5045 5181
all 5182
all 5183
spec 1941 112 2138
spec 5184 17 5185
spec 5031 5 5186
spec 4939 1 5187
mp 1807 5188 2138
= 7 255
imp 5190 89
all 5191
imp 5192 89
imp 5193 2932
all 5194
imp 1520 5195
imp 5195 1520
imp 5197 89
imp 5196 5198
imp 5199 89
= 17 0
imp 5201 89
imp 1354 2992
all 5203
imp 5202 5204
imp 5204 5202
imp 5206 89
imp 5205 5207
imp 5208 89
= 1 127
imp 5210 89
imp 5202 4037
imp 4037 5202
imp 5213 89
imp 5212 5214
= 2564 4043
imp 5216 89
all 5217
imp 5218 89
+ 4048 229
= 17 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 5227 4140
imp 5228 89
imp 5229 89
imp 415 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
spec 4322 17 2138
mp 5238 5239 2138
mp 5212 2138 2138
intro 5241
intro 5242
mp 5215 5240 5243
intro 5244
dne 5245
= 69 0
imp 5247 89
= 629 0
imp 5249 89
imp 5250 4036
spec 1522 17 2138
spec 5251 5 5252
subst 192 112 69 2138 2138
mp 5248 5253 5254
mp 5202 5246 5255
spec 4034 1 5256
= 8 229
imp 5258 89
all 5259
imp 5260 89
spec 210 1 2138
spec 209 127 5262
spec 643 1 2138
spec 642 127 5264
mp 1354 5265 2138
mp 5261 5263 5266
mp 5211 5267 2138
mp 1175 5257 5268
mp 2992 2138 5269
intro 5270
imp 5250 192
spec 1525 17 2138
spec 5272 5 5273
mp 5248 5274 5254
= 530 4043
imp 5276 89
all 5277
imp 5278 89
+ 4048 0
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 4916
imp 5288 89
imp 5289 89
imp 415 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 4890 4916
imp 5299 89
imp 5300 89
imp 415 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
= 2564 4153
imp 5310 89
all 5311
imp 5312 89
+ 4158 229
= 17 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5313 5319
imp 5320 89
s 1022
* 5322 1394
s 5323
= 7 5324
imp 5325 89
all 5326
imp 5327 89
* 1 5324
+ 5329 5
= 1626 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5328 5335
imp 5336 89
imp 5337 471
imp 5338 89
imp 5339 89
imp 1635 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 501
imp 5349 89
imp 5350 89
imp 431 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 4170 5359
all 5360
imp 5361 89
imp 5321 5362
imp 5363 89
imp 5364 89
imp 415 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 4166 5362
imp 5374 89
imp 5375 89
imp 415 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 2769
imp 5373 5385
* 1277 5
s 5387
= 864 5388
imp 5389 89
all 5390
imp 5391 89
* 1 5388
+ 5393 127
= 17 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5392 5399
imp 5400 89
= 7 439
imp 5402 89
all 5403
imp 5404 89
s 1394
* 5406 1626
s 5407
= 7 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 5
= 1722 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 5421 471
imp 5422 89
imp 5423 89
imp 1731 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 501
imp 5433 89
imp 5434 89
imp 431 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5405 5443
all 5444
imp 5445 89
imp 5401 5446
imp 5447 89
imp 5448 89
imp 415 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
= 349 5388
imp 5458 89
all 5459
imp 5460 89
+ 5393 112
= 17 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5461 5467
imp 5468 89
imp 5469 5446
imp 5470 89
imp 5471 89
imp 415 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 104
imp 5457 5481
all 5482
s 1626
* 5484 1722
s 5485
= 7 5486
imp 5487 89
all 5488
imp 5489 89
* 1 5486
+ 5491 5
= 1808 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5490 5497
imp 5498 89
imp 5499 471
imp 5500 89
imp 5501 89
imp 2263 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 501
imp 5511 89
imp 5512 89
imp 431 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 1014 5521
all 5522
imp 5523 89
imp 1010 5524
imp 5525 89
imp 5526 89
imp 415 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 1619 5524
imp 5536 89
imp 5537 89
imp 415 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 104
imp 5535 5547
all 5548
all 5549
* 1033 1808
s 5551
= 7 5552
imp 5553 89
all 5554
imp 5555 89
* 1 5552
+ 5557 5
= 1815 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5556 5563
imp 5564 89
imp 5565 471
imp 5566 89
imp 5567 89
imp 1824 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 501
imp 5577 89
imp 5578 89
imp 431 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 1014 5587
all 5588
imp 5589 89
imp 1010 5590
imp 5591 89
imp 5592 89
imp 415 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 1619 5590
imp 5602 89
imp 5603 89
imp 415 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 104
imp 5601 5613
all 5614
all 5615
all 5616
= 2409 1024
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 1021 5622
imp 5623 89
= 2409 1041
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 1039 5629
imp 5630 89
imp 5631 471
imp 5632 89
imp 5633 89
imp 5624 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 501
imp 5643 89
imp 5644 89
imp 431 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 1014 5653
all 5654
imp 5655 89
imp 1010 5656
imp 5657 89
imp 5658 89
imp 415 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 1619 5656
imp 5668 89
imp 5669 89
imp 415 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 104
imp 5667 5679
all 5680
all 5681
all 5682
all 5683
spec 1960 256 2138
spec 5684 229 5685
spec 5617 127 5686
spec 5550 127 5687
spec 5483 5 5688
spec 5386 0 5689
mp 5309 5690 2138
mp 5298 5691 2138
intro 5692
subst 4032 1 127 2138 2138
mp 5298 5693 5694
mp 1519 5275 5695
intro 5696
mp 2992 2138 5697
intro 5698
mp 5211 5271 5699
intro 5700
dne 5701
intro 5702
gen 5703
intro 5704
mp 5205 2138 5705
= 1 112
refl 17
law 5708
subst 5707 17 59 2138 5709
= 70 0
imp 5711 89
imp 192 5712
imp 5202 5713
spec 1566 5 2138
spec 5714 1 5715
imp 1175 2992
all 5717
imp 1520 5718
imp 5718 1520
imp 5720 89
imp 5719 5721
imp 4913 4140
imp 5723 89
imp 5724 89
imp 415 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 192 4037
imp 4037 192
imp 5735 89
imp 5734 5736
imp 5737 89
imp 5733 5738
spec 5739 5 2138
mp 1900 5740 2138
mp 5720 2138 2138
intro 5742
intro 5743
mp 5722 5741 5744
intro 5745
dne 5746
imp 1149 4033
spec 5748 1 2138
= 2741 273
imp 5750 89
all 5751
imp 5752 89
+ 256 1
= 5754 5
imp 5755 89
all 5756
imp 5757 89
imp 5758 186
imp 963 5759
spec 4730 127 4731
spec 5760 255 5761
mp 1175 5762 2138
spec 102 127 2138
mp 5753 5763 5764
mp 1354 5749 5765
intro 5766
gen 5767
mp 5718 5747 5768
mp 1520 5716 5769
= 530 1370
imp 5771 89
all 5772
imp 5773 89
+ 1375 0
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5774 5780
imp 5781 89
imp 5782 1915
imp 5783 89
imp 5784 89
imp 415 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
= 864 255
imp 5794 89
all 5795
imp 5796 89
spec 5203 112 2138
spec 92 239 2138
mp 5797 5798 5799
subst 4927 1 0 2138 2138
mp 5793 5800 5801
intro 5802
mp 192 5770 5803
subst 192 59 17 5710 5804
intro 5805
mp 5206 5706 5806
intro 5807
intro 5808
mp 1498 2138 2138
intro 5810
intro 5811
mp 1927 2138 5812
intro 5813
dne 5814
mp 1498 5809 5815
intro 5816
mp 1926 2138 2138
intro 5818
intro 5819
mp 1927 2138 5820
intro 5821
dne 5822
mp 1926 5817 5823
intro 5824
mp 1928 2138 2138
intro 5826
intro 5827
mp 1930 2138 5828
intro 5829
dne 5830
mp 1928 5825 5831
intro 5832
mp 1900 2138 2138
intro 5834
intro 5835
mp 1930 2138 5836
intro 5837
dne 5838
mp 1900 5833 5839
intro 5840
mp 1931 5841 2138
mp 5209 2138 5842
intro 5843
gen 5844
mp 1933 2138 5845
intro 5846
dne 5847
mp 5200 2138 5848
intro 5849
gen 5850
mp 1936 5189 5851
intro 5852
dne 5853
intro 5854
gen 5855
intro 5856
gen 5857
mp 4654 4852 5858
gen 5859
gen 5860
mp 2058 4643 5861
intro 5862
= 864 1132
imp 5864 89
all 5865
imp 5866 89
+ 1137 127
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 1152
imp 5876 89
imp 5877 89
imp 415 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 4864 1152
imp 5887 89
imp 5888 89
imp 415 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 104
imp 5886 5898
all 5899
all 5900
imp 1957 5901
all 5902
= 864 402
imp 5904 89
all 5905
imp 5906 89
+ 407 127
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 419 1228
all 5916
imp 5917 89
imp 5915 5918
imp 5919 89
imp 5920 89
imp 415 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 1261 5918
imp 5930 89
imp 5931 89
imp 415 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 104
imp 5929 5941
all 5942
all 5943
ind 1957
imp 419 1070
all 5946
imp 5947 89
imp 1261 5948
imp 5949 89
imp 5950 89
imp 415 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 1329
imp 419 3517
all 5961
imp 5962 89
imp 1261 5963
imp 5964 89
imp 5965 89
imp 415 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 1329
all 5975
= 1626 1269
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 1267 5981
imp 5982 89
= 1626 1285
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 1283 5988
imp 5989 89
imp 5990 471
imp 5991 89
imp 5992 89
imp 5983 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 501
imp 6002 89
imp 6003 89
imp 431 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 419 6012
all 6013
imp 6014 89
imp 1261 6015
imp 6016 89
imp 6017 89
imp 415 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 1329
all 6027
all 6028
spec 1333 127 2138
spec 6029 112 6030
spec 5976 17 6031
spec 5960 1 6032
mp 5940 6033 2138
subst 4744 1 51 6034 4842
spec 5960 5 6032
mp 5929 6036 2138
subst 2769 51 1 6035 6037
intro 6038
intro 6039
gen 6040
gen 6041
mp 5944 5945 6042
imp 4060 5359
all 6044
imp 6045 89
imp 4890 6046
imp 6047 89
imp 6048 89
imp 415 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
* 1471 432
s 6058
= 169 6059
imp 6060 89
all 6061
imp 6062 89
* 1 6059
+ 6064 17
= 439 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6063 6070
imp 6071 89
imp 6072 474
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
= 112 59
imp 6081 89
imp 6080 6082
imp 6083 89
imp 6084 89
imp 6057 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
s 1100
* 6093 5
s 6094
= 349 6095
imp 6096 89
all 6097
imp 6098 89
* 1 6095
+ 6100 112
= 17 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6099 6106
imp 6107 89
= 7 1471
imp 6109 89
all 6110
imp 6111 89
imp 6112 1441
all 6113
imp 6114 89
imp 6108 6115
imp 6116 89
imp 6117 89
imp 415 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
= 864 4153
imp 6127 89
all 6128
imp 6129 89
+ 4158 127
= 17 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6130 6136
imp 6137 89
imp 4170 5443
all 6139
imp 6140 89
imp 6138 6141
imp 6142 89
imp 6143 89
imp 415 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
= 169 4656
imp 6153 89
all 6154
imp 6155 89
+ 4661 17
= 1032 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6156 6162
imp 6163 89
imp 6164 1295
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 1499
imp 6173 89
imp 6174 89
imp 6152 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6126 6183
imp 1354 5359
all 6185
imp 6186 89
imp 1350 6187
imp 6188 89
imp 6189 89
imp 415 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 1387 5521
all 6199
imp 6200 89
imp 1383 6201
imp 6202 89
imp 6203 89
imp 415 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
* 1100 1032
s 6213
= 169 6214
imp 6215 89
all 6216
imp 6217 89
* 1 6214
+ 6219 17
= 1015 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6218 6225
imp 6226 89
imp 6227 1209
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 1499
imp 6236 89
imp 6237 89
imp 6212 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6198 6246
all 6247
imp 1354 1768
all 6249
imp 6250 89
imp 1350 6251
imp 6252 89
imp 6253 89
imp 415 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
* 1404 1808
s 6263
= 7 6264
imp 6265 89
all 6266
imp 6267 89
* 1 6264
+ 6269 5
= 1815 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6268 6275
imp 6276 89
imp 6277 471
imp 6278 89
imp 6279 89
imp 1824 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 501
imp 6289 89
imp 6290 89
imp 431 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 1387 6299
all 6300
imp 6301 89
imp 1383 6302
imp 6303 89
imp 6304 89
imp 415 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
= 169 3824
imp 6314 89
all 6315
imp 6316 89
+ 3829 17
= 1022 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6317 6323
imp 6324 89
* 1471 1015
s 6326
= 7 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 5
= 1022 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
imp 6340 471
imp 6341 89
imp 6342 89
imp 6325 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 1499
imp 6352 89
imp 6353 89
imp 6313 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6262 6362
all 6363
all 6364
imp 1354 3590
all 6366
imp 6367 89
imp 1350 6368
imp 6369 89
imp 6370 89
imp 415 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
= 2409 1396
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 1393 6384
imp 6385 89
= 2409 1412
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 1410 6391
imp 6392 89
imp 6393 471
imp 6394 89
imp 6395 89
imp 6386 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 501
imp 6405 89
imp 6406 89
imp 431 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 1387 6415
all 6416
imp 6417 89
imp 1383 6418
imp 6419 89
imp 6420 89
imp 415 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
= 1394 1463
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 1461 6434
imp 6435 89
= 1394 1479
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 1477 6441
imp 6442 89
imp 6443 471
imp 6444 89
imp 6445 89
imp 6436 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 1499
imp 6455 89
imp 6456 89
imp 6429 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6379 6465
all 6466
all 6467
all 6468
spec 1515 229 2138
spec 6469 127 6470
spec 6365 112 6471
spec 6248 17 6472
spec 6184 5 6473
mp 5886 6474 2138
imp 5405 5521
all 6476
imp 6477 89
imp 5401 6478
imp 6479 89
imp 6480 89
imp 415 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
* 1277 1032
s 6490
= 169 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 17
= 1015 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
imp 6504 1209
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
= 127 59
imp 6513 89
imp 6512 6514
imp 6515 89
imp 6516 89
imp 6489 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
s 1471
* 6525 5
s 6526
= 2564 6527
imp 6528 89
all 6529
imp 6530 89
* 1 6527
+ 6532 229
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6531 6538
imp 6539 89
= 7 450
imp 6541 89
all 6542
imp 6543 89
imp 6544 5359
all 6545
imp 6546 89
imp 6540 6547
imp 6548 89
imp 6549 89
imp 415 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
s 450
* 6559 5
s 6560
= 349 6561
imp 6562 89
all 6563
imp 6564 89
* 1 6561
+ 6566 112
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6565 6572
imp 6573 89
= 7 1277
imp 6575 89
all 6576
imp 6577 89
imp 6578 5443
all 6579
imp 6580 89
imp 6574 6581
imp 6582 89
imp 6583 89
imp 415 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
* 1191 5
s 6593
= 864 6594
imp 6595 89
all 6596
imp 6597 89
* 1 6594
+ 6599 127
= 17 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6598 6605
imp 6606 89
= 7 1032
imp 6608 89
all 6609
imp 6610 89
s 1722
* 6612 1808
s 6613
= 7 6614
imp 6615 89
all 6616
imp 6617 89
* 1 6614
+ 6619 5
= 1815 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6618 6625
imp 6626 89
imp 6627 471
imp 6628 89
imp 6629 89
imp 1824 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 501
imp 6639 89
imp 6640 89
imp 431 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6611 6649
all 6650
imp 6651 89
imp 6607 6652
imp 6653 89
imp 6654 89
imp 415 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
* 1191 1015
s 6664
= 169 6665
imp 6666 89
all 6667
imp 6668 89
* 1 6665
+ 6670 17
= 1022 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6669 6676
imp 6677 89
imp 6678 1051
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 1499
imp 6687 89
imp 6688 89
imp 6663 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6592 6697
imp 1354 5521
all 6699
imp 6700 89
imp 1350 6701
imp 6702 89
imp 6703 89
imp 415 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
s 1808
* 6713 1815
s 6714
= 7 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 5
= 2409 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
imp 6728 471
imp 6729 89
imp 6730 89
imp 4075 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 501
imp 6740 89
imp 6741 89
imp 431 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 1387 6750
all 6751
imp 6752 89
imp 1383 6753
imp 6754 89
imp 6755 89
imp 415 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
* 1100 1022
s 6765
= 169 6766
imp 6767 89
all 6768
imp 6769 89
* 1 6766
+ 6771 17
= 1394 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6770 6777
imp 6778 89
imp 6779 1422
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 1499
imp 6788 89
imp 6789 89
imp 6764 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6712 6798
all 6799
imp 1354 1861
all 6801
imp 6802 89
imp 1350 6803
imp 6804 89
imp 6805 89
imp 415 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
* 1404 2409
s 6815
= 7 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 5
= 4177 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
imp 6829 471
imp 6830 89
imp 6831 89
imp 4186 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 501
imp 6841 89
imp 6842 89
imp 431 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 1387 6851
all 6852
imp 6853 89
imp 1383 6854
imp 6855 89
imp 6856 89
imp 415 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
* 1100 1394
s 6866
= 169 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 17
= 1626 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
* 1471 1394
s 6881
= 7 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 5
= 1626 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
imp 6895 471
imp 6896 89
imp 6897 89
imp 6880 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 1499
imp 6907 89
imp 6908 89
imp 6865 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6814 6917
all 6918
all 6919
= 2409 1183
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 1181 6925
imp 6926 89
= 2409 1199
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 1197 6932
imp 6933 89
imp 6934 471
imp 6935 89
imp 6936 89
imp 6927 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 501
imp 6946 89
imp 6947 89
imp 431 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 1354 6956
all 6957
imp 6958 89
imp 1350 6959
imp 6960 89
imp 6961 89
imp 415 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
= 4329 1396
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 1393 6975
imp 6976 89
= 4329 1412
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 1410 6982
imp 6983 89
imp 6984 471
imp 6985 89
imp 6986 89
imp 6977 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 501
imp 6996 89
imp 6997 89
imp 431 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 1387 7006
all 7007
imp 7008 89
imp 1383 7009
imp 7010 89
imp 7011 89
imp 415 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
= 1722 1463
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 1461 7025
imp 7026 89
= 1722 1479
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 1477 7032
imp 7033 89
imp 7034 471
imp 7035 89
imp 7036 89
imp 7027 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 1499
imp 7046 89
imp 7047 89
imp 7020 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 6970 7056
all 7057
all 7058
all 7059
spec 1515 263 2138
spec 7060 256 7061
spec 6920 229 7062
spec 6800 127 7063
spec 6698 17 7064
mp 6558 7065 2138
= 229 127
= 256 1
= 1127 1
= 1 229
refl 127
law 7071
subst 7070 127 59 2138 7072
* 1 112
= 7074 69
= 2628 5388
imp 7076 89
all 7077
imp 7078 89
+ 5393 256
= 17 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7079 7085
imp 7086 89
imp 7087 6478
imp 7088 89
imp 7089 89
imp 415 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
+ 1471 1
= 7099 6594
imp 7100 89
all 7101
imp 7102 89
+ 6599 263
= 17 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7103 7109
imp 7110 89
imp 7111 6652
imp 7112 89
imp 7113 89
imp 415 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
= 349 6594
imp 7123 89
all 7124
imp 7125 89
+ 6599 112
= 17 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7126 7132
imp 7133 89
imp 7134 6652
imp 7135 89
imp 7136 89
imp 415 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 2569
imp 7122 7146
* 1033 5
s 7148
= 864 7149
imp 7150 89
all 7151
imp 7152 89
* 1 7149
+ 7154 127
= 17 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7153 7160
imp 7161 89
= 7 1015
imp 7163 89
all 7164
imp 7165 89
imp 7166 6750
all 7167
imp 7168 89
imp 7162 7169
imp 7170 89
imp 7171 89
imp 415 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
= 349 7149
imp 7181 89
all 7182
imp 7183 89
+ 7154 112
= 17 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7184 7190
imp 7191 89
imp 7192 7169
imp 7193 89
imp 7194 89
imp 415 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 104
imp 7180 7204
all 7205
spec 7206 112 2138
spec 7147 5 7207
mp 7098 7208 2138
mp 6489 7209 2138
refl 112
law 7211
subst 5210 112 5 7210 7212
= 70 69
+ 5 127
= 7215 1
imp 7216 89
+ 1 127
= 7218 5
imp 7217 7219
imp 7220 89
imp 1206 7221
imp 7222 89
imp 7223 89
imp 6504 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
+ 5 229
= 7233 1
imp 7234 89
+ 1 229
= 7236 5
imp 7235 7237
imp 7238 89
imp 1048 7239
imp 7240 89
imp 7241 89
imp 6678 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
= 112 1
imp 6686 7251
imp 7250 7252
* 1033 1022
s 7254
= 169 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 17
= 1394 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
imp 1419 1544
imp 7269 89
imp 7270 89
imp 7268 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7268 1422
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 104
imp 7279 7288
all 7289
imp 5337 1544
imp 7291 89
imp 7292 89
imp 1635 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 5348 104
imp 7301 7302
all 7303
all 7304
* 1100 1626
s 7306
= 7 7307
imp 7308 89
all 7309
imp 7310 89
* 1 7307
+ 7312 5
= 1722 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7311 7318
imp 7319 89
imp 7320 1544
imp 7321 89
imp 7322 89
imp 1731 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7320 471
imp 7332 89
imp 7333 89
imp 1731 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 104
imp 7331 7343
all 7344
all 7345
all 7346
= 1808 1092
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 1090 7352
imp 7353 89
= 1808 1108
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 1106 7359
imp 7360 89
imp 7361 1544
imp 7362 89
imp 7363 89
imp 7354 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7361 471
imp 7373 89
imp 7374 89
imp 7354 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 104
imp 7372 7384
all 7385
all 7386
all 7387
all 7388
spec 1562 432 2138
spec 7389 449 7390
spec 7347 263 7391
spec 7305 256 7392
spec 7290 17 7393
spec 7253 1 7394
mp 7232 7395 2138
mp 6512 7396 2138
subst 5707 17 1 7397 5709
refl 59
law 7399
subst 7214 1 17 7398 7400
subst 7075 5 112 7213 7401
subst 7069 59 127 7073 7402
subst 7068 685 127 7403 2138
intro 7404
mp 6513 2138 2138
intro 7406
intro 7407
mp 6515 2138 7408
intro 7409
dne 7410
mp 6513 7405 7411
intro 7412
mp 6512 2138 2138
intro 7414
intro 7415
mp 6515 2138 7416
intro 7417
dne 7418
mp 6512 7413 7419
intro 7420
mp 6516 2138 2138
intro 7422
intro 7423
mp 6518 2138 7424
intro 7425
dne 7426
mp 6516 7421 7427
intro 7428
mp 6489 2138 2138
intro 7430
intro 7431
mp 6518 2138 7432
intro 7433
dne 7434
mp 6489 7429 7435
intro 7436
mp 6519 7437 2138
mp 7067 2138 7438
intro 7439
gen 7440
mp 6521 2138 7441
intro 7442
dne 7443
mp 2623 2138 7444
intro 7445
gen 7446
mp 6524 7066 7447
intro 7448
dne 7449
intro 7450
mp 6081 2138 2138
intro 7452
intro 7453
mp 6083 2138 7454
intro 7455
dne 7456
mp 6081 7451 7457
intro 7458
mp 6080 2138 2138
intro 7460
intro 7461
mp 6083 2138 7462
intro 7463
dne 7464
mp 6080 7459 7465
intro 7466
mp 6084 2138 2138
intro 7468
intro 7469
mp 6086 2138 7470
intro 7471
dne 7472
mp 6084 7467 7473
intro 7474
mp 6057 2138 2138
intro 7476
intro 7477
mp 6086 2138 7478
intro 7479
dne 7480
mp 6057 7475 7481
intro 7482
mp 6087 7483 2138
mp 2559 2138 7484
intro 7485
gen 7486
mp 6089 2138 7487
intro 7488
dne 7489
mp 37 2138 7490
intro 7491
gen 7492
mp 6092 6475 7493
intro 7494
dne 7495
intro 7496
intro 7497
gen 7498
gen 7499
intro 7500
gen 7501
mp 5903 6043 7502
gen 7503
gen 7504
gen 7505
mp 1961 5863 7506
intro 7507
imp 4927 6082
imp 7509 89
imp 7510 89
imp 4901 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 6138 4251
imp 7520 89
imp 7521 89
imp 415 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 5384 6514
imp 7531 89
imp 7532 89
imp 7530 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
* 1100 112
s 7542
= 169 7543
imp 7544 89
all 7545
imp 7546 89
* 1 7543
+ 7548 17
= 127 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7547 7554
imp 7555 89
* 6093 112
s 7557
= 484 7558
imp 7559 89
all 7560
imp 7561 89
* 1 7558
+ 7563 69
= 127 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7562 7569
imp 7570 89
imp 7571 89
imp 5384 7572
imp 7573 89
imp 7574 89
imp 7556 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
spec 1794 112 2138
mp 5797 7583 5799
imp 5405 4400
all 7585
imp 7586 89
imp 5401 7587
imp 7588 89
imp 7589 89
imp 415 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
= 229 59
imp 7599 89
imp 5480 7600
imp 7601 89
imp 7602 89
imp 7598 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
* 273 4329
s 7612
= 169 7613
imp 7614 89
all 7615
imp 7616 89
* 1 7613
+ 7618 17
= 4476 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7617 7624
imp 7625 89
* 1191 4329
s 7627
= 7 7628
imp 7629 89
all 7630
imp 7631 89
* 1 7628
+ 7633 5
= 4476 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7632 7639
imp 7640 89
imp 7641 471
imp 7642 89
imp 7643 89
imp 7626 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 501
imp 7653 89
imp 7654 89
imp 431 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 1014 7663
all 7664
imp 7665 89
imp 1619 7666
imp 7667 89
imp 7668 89
imp 415 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 501
imp 7678 89
imp 7679 89
imp 431 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 6611 7688
all 7689
imp 7690 89
imp 6607 7691
imp 7692 89
imp 7693 89
imp 415 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 6611 5521
all 7703
imp 7704 89
imp 7134 7705
imp 7706 89
imp 7707 89
imp 415 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
= 256 59
imp 7717 89
imp 7716 7718
imp 7719 89
imp 7720 89
imp 7702 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
= 2564 5388
imp 7730 89
all 7731
imp 7732 89
+ 5393 229
= 17 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7733 7739
imp 7740 89
imp 7741 7587
imp 7742 89
imp 7743 89
imp 415 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
= 229 70
imp 7753 89
imp 5480 7754
imp 7755 89
imp 7756 89
imp 7752 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
spec 7727 5 2138
spec 7760 1 2138
= 229 408
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 406 7769
imp 7770 89
= 229 4906
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 4905 7776
imp 7777 89
= 449 424
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 423 7783
imp 7784 89
= 449 493
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 491 7790
imp 7791 89
imp 7792 89
imp 4126 7793
imp 7794 89
imp 7795 89
imp 7785 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 4060 7804
all 7805
imp 7806 89
imp 7778 7807
imp 7808 89
imp 7809 89
imp 7771 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
spec 7528 112 2138
* 51 112
s 7817
= 400 7818
imp 7819 89
all 7820
imp 7821 89
* 1 7818
+ 7823 51
= 127 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7822 7829
imp 7830 89
* 485 256
s 7832
= 484 7833
imp 7834 89
all 7835
imp 7836 89
* 1 7833
+ 7838 69
= 263 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7837 7844
imp 7845 89
imp 7846 89
imp 1875 7847
imp 7848 89
imp 7849 89
imp 2586 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 1387 7858
all 7859
imp 7860 89
imp 7556 7861
imp 7862 89
imp 7863 89
imp 7831 7864
imp 7865 89
spec 7813 17 2138
mp 7831 2138 2138
mp 7556 2138 2138
* 485 263
s 7870
= 484 7871
imp 7872 89
all 7873
imp 7874 89
* 1 7871
+ 7876 69
= 449 7877
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 7875 7882
imp 7883 89
imp 7884 89
imp 4126 7885
imp 7886 89
imp 7887 89
imp 1582 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 6544 7896
spec 7897 1 2138
+ 263 1
= 7899 1471
imp 7900 89
all 7901
imp 7902 89
+ 449 1
= 7904 5
imp 7905 89
all 7906
imp 7907 89
imp 7908 186
imp 2677 7909
spec 4730 256 4731
spec 7910 1100 7911
mp 1387 7912 2138
spec 102 256 2138
mp 7903 7913 7914
mp 6112 7898 7915
intro 7916
gen 7917
mp 7860 7869 7918
intro 7919
mp 7863 7868 7920
intro 7921
mp 7866 7867 7922
intro 7923
mp 7815 7816 7924
intro 7925
mp 7530 2138 7926
mp 5384 2138 2138
= 2564 7558
imp 7929 89
all 7930
imp 7931 89
+ 7563 229
= 127 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 7932 7938
imp 7939 89
* 6525 127
s 7941
= 2628 7942
imp 7943 89
all 7944
imp 7945 89
* 1 7942
+ 7947 256
= 229 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7946 7953
imp 7954 89
= 7 7942
imp 7956 89
all 7957
imp 7958 89
+ 7947 5
= 229 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7959 7965
imp 7966 89
= 229 1
imp 7967 7968
imp 7955 7969
* 6559 229
s 7971
= 169 7972
imp 7973 89
all 7974
imp 7975 89
* 1 7972
+ 7977 17
= 256 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7976 7983
imp 7984 89
= 7 7972
imp 7986 89
all 7987
imp 7988 89
+ 7977 5
= 256 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7989 7995
imp 7996 89
imp 7997 104
imp 7985 7998
all 7999
imp 332 104
imp 2586 8001
all 8002
all 8003
= 449 247
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 245 8009
imp 8010 89
imp 8011 104
imp 7785 8012
all 8013
all 8014
all 8015
spec 919 112 2138
spec 8016 17 8017
spec 8004 273 8018
spec 8000 127 8019
spec 7970 59 8020
mp 7940 8021 2138
mp 7571 8022 2138
mp 6513 7928 8023
intro 8024
mp 7532 7927 8025
intro 8026
mp 7535 7764 8027
intro 8028
mp 7762 7763 8029
intro 8030
intro 8031
mp 7571 2138 2138
intro 8033
intro 8034
mp 7573 2138 8035
intro 8036
dne 8037
mp 7571 8032 8038
intro 8039
intro 7928
intro 8041
mp 7573 2138 8042
intro 8043
dne 8044
mp 5384 8040 8045
intro 8046
mp 7574 2138 2138
intro 8048
intro 8049
mp 7576 2138 8050
intro 8051
dne 8052
mp 7574 8047 8053
intro 8054
intro 7869
intro 8056
mp 7576 2138 8057
intro 8058
dne 8059
mp 7556 8055 8060
intro 8061
mp 7577 8062 2138
mp 7729 2138 8063
intro 8064
gen 8065
mp 7579 2138 8066
intro 8067
dne 8068
mp 7611 2138 8069
intro 8070
gen 8071
mp 7582 7584 8072
intro 8073
dne 8074
intro 8075
mp 1795 2138 2138
intro 8077
intro 8078
mp 1797 2138 8079
intro 8080
dne 8081
mp 1795 8076 8082
intro 8083
mp 1350 2138 2138
intro 8085
intro 8086
mp 1797 2138 8087
intro 8088
dne 8089
mp 1350 8084 8090
intro 8091
mp 1798 2138 2138
intro 8093
intro 8094
mp 1800 2138 8095
intro 8096
dne 8097
mp 1798 8092 8098
intro 8099
mp 415 2138 2138
intro 8101
intro 8102
mp 1800 2138 8103
intro 8104
dne 8105
mp 415 8100 8106
intro 8107
mp 1801 8108 2138
mp 7541 2138 8109
intro 8110
gen 8111
mp 1803 2138 8112
intro 8113
dne 8114
mp 7519 2138 8115
intro 8116
gen 8117
mp 1806 2138 8118
intro 8119
dne 8120
intro 8121
gen 8122
gen 8123
gen 8124
gen 8125
mp 1942 7508 8126
intro 8127
= 5 51
= 17 51
* 51 17
s 8131
= 864 8132
imp 8133 89
all 8134
imp 8135 89
* 1 8132
+ 8137 127
= 112 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8136 8143
imp 8144 89
= 7 8132
imp 8146 89
all 8147
imp 8148 89
+ 8137 5
= 112 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 8157 7251
imp 8145 8158
= 169 7818
imp 8160 89
all 8161
imp 8162 89
+ 7823 17
= 127 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8163 8169
imp 8170 89
= 7 7818
imp 8172 89
all 8173
imp 8174 89
+ 7823 5
= 127 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8175 8181
imp 8182 89
imp 8183 104
imp 8171 8184
all 8185
= 256 424
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 423 8191
imp 8192 89
= 256 247
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 245 8198
imp 8199 89
imp 8200 104
imp 8193 8201
all 8202
all 8203
all 8204
spec 919 5 2138
spec 8205 1 8206
spec 917 0 8207
spec 8186 17 8208
spec 8159 51 8209
mp 1261 8210 2138
mp 415 8211 2138
intro 8212
mp 1699 2138 2138
intro 8214
intro 8215
mp 1701 2138 8216
intro 8217
dne 8218
mp 1699 8213 8219
intro 8220
mp 1261 2138 2138
intro 8222
intro 8223
mp 1701 2138 8224
intro 8225
dne 8226
mp 1261 8221 8227
intro 8228
mp 1702 2138 2138
intro 8230
intro 8231
mp 1704 2138 8232
intro 8233
dne 8234
mp 1702 8229 8235
intro 8236
mp 1704 2138 8103
intro 8238
dne 8239
mp 415 8237 8240
intro 8241
mp 1705 8242 2138
mp 8130 2138 8243
intro 8244
gen 8245
mp 1707 2138 8246
intro 8247
dne 8248
mp 8129 2138 8249
intro 8250
gen 8251
mp 1710 2138 8252
intro 8253
dne 8254
intro 8255
gen 8256
gen 8257
gen 8258
mp 1715 8128 8259
intro 8260
imp 539 1594
all 8262
imp 192 8263
imp 8263 192
imp 8265 89
imp 8264 8266
imp 8267 89
imp 1368 8268
all 8269
imp 1603 8270
all 8271
imp 2586 298
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 419 8281
all 8282
imp 192 8283
imp 8283 192
imp 8285 89
imp 8284 8286
imp 8287 89
imp 1328 8288
all 8289
ind 1603
mp 8284 2138 4742
imp 5940 1329
imp 419 3130
all 8294
imp 8295 89
imp 1261 8296
imp 8297 89
imp 8298 89
imp 415 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 1329
all 8308
= 1394 1269
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 1267 8314
imp 8315 89
= 1394 1285
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 1283 8321
imp 8322 89
imp 8323 471
imp 8324 89
imp 8325 89
imp 8316 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 501
imp 8335 89
imp 8336 89
imp 431 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 419 8345
all 8346
imp 8347 89
imp 1261 8348
imp 8349 89
imp 8350 89
imp 415 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 1329
all 8360
all 8361
spec 1333 112 2138
spec 8362 17 8363
spec 8309 5 8364
spec 8293 1 8365
mp 1328 8366 2138
subst 4744 1 51 8367 4842
subst 192 51 1 8368 4845
intro 8369
mp 8285 8292 8370
intro 8371
intro 8372
gen 8373
mp 8290 8291 8374
imp 6080 1499
imp 8376 89
imp 8377 89
imp 6057 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 5897 8386
imp 1354 1441
all 8388
imp 8389 89
imp 1350 8390
imp 8391 89
imp 8392 89
imp 415 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 1387 5443
all 8402
imp 8403 89
imp 1383 8404
imp 8405 89
imp 8406 89
imp 415 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
= 169 3321
imp 8416 89
all 8417
imp 8418 89
+ 3326 17
= 1032 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8419 8425
imp 8426 89
imp 8427 1295
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 1499
imp 8436 89
imp 8437 89
imp 8415 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8401 8446
all 8447
imp 1354 1672
all 8449
imp 8450 89
imp 1350 8451
imp 8452 89
imp 8453 89
imp 415 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
* 1404 1722
s 8463
= 7 8464
imp 8465 89
all 8466
imp 8467 89
* 1 8464
+ 8469 5
= 1808 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8468 8475
imp 8476 89
imp 8477 471
imp 8478 89
imp 8479 89
imp 2263 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 501
imp 8489 89
imp 8490 89
imp 431 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 1387 8499
all 8500
imp 8501 89
imp 1383 8502
imp 8503 89
imp 8504 89
imp 415 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 3772 471
imp 8514 89
imp 8515 89
imp 6227 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 1499
imp 8525 89
imp 8526 89
imp 8513 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8462 8535
all 8536
all 8537
imp 1354 3392
all 8539
imp 8540 89
imp 1350 8541
imp 8542 89
imp 8543 89
imp 415 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
= 1815 1396
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 1393 8557
imp 8558 89
= 1815 1412
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 1410 8564
imp 8565 89
imp 8566 471
imp 8567 89
imp 8568 89
imp 8559 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 501
imp 8578 89
imp 8579 89
imp 431 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 1387 8588
all 8589
imp 8590 89
imp 1383 8591
imp 8592 89
imp 8593 89
imp 415 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
= 1022 1463
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 1461 8607
imp 8608 89
= 1022 1479
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 1477 8614
imp 8615 89
imp 8616 471
imp 8617 89
imp 8618 89
imp 8609 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 1499
imp 8628 89
imp 8629 89
imp 8602 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8552 8638
all 8639
all 8640
all 8641
spec 1515 127 2138
spec 8642 112 8643
spec 8538 17 8644
spec 8448 5 8645
spec 8387 1 8646
mp 1368 8647 2138
imp 1486 295
imp 8649 89
imp 8650 89
imp 3156 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 5193 8660
all 8661
imp 1520 8662
imp 8662 1520
imp 8664 89
imp 8663 8665
imp 8666 89
imp 465 295
imp 8668 89
imp 8669 89
imp 3254 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 1354 8679
all 8680
imp 5202 8681
imp 8681 5202
imp 8683 89
imp 8682 8684
imp 8685 89
imp 1292 295
imp 8687 89
imp 8688 89
imp 3319 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 1014 8698
all 8699
imp 5202 8700
imp 8700 5202
imp 8702 89
imp 8701 8703
imp 5227 6046
imp 8705 89
imp 8706 89
imp 415 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 4166 6141
imp 8716 89
imp 8717 89
imp 415 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 1206 295
imp 8727 89
imp 8728 89
imp 3757 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 1387 8738
all 8739
imp 192 8740
imp 8740 192
imp 8742 89
imp 8741 8743
imp 8744 89
imp 8726 8745
spec 8746 17 2138
mp 8715 8747 2138
mp 8701 2138 2138
intro 8749
intro 8750
mp 8704 8748 8751
intro 8752
dne 8753
mp 5202 8754 5255
spec 8699 1 8755
mp 1175 8756 5268
mp 8679 2138 8757
intro 8758
imp 6072 8670
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 465 1544
imp 8768 89
imp 8769 89
imp 6072 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 1292 7221
imp 8779 89
imp 8780 89
imp 6164 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 6172 2769
imp 8789 8790
imp 1206 1544
imp 8792 89
imp 8793 89
imp 6504 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 6512 104
imp 8802 8803
all 8804
imp 1048 1544
imp 8806 89
imp 8807 89
imp 1031 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 1059 104
imp 8816 8817
all 8818
all 8819
= 7 6766
imp 8821 89
all 8822
imp 8823 89
+ 6771 5
= 1394 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8824 8830
imp 8831 89
imp 8832 1544
imp 8833 89
imp 8834 89
imp 1403 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8832 471
imp 8844 89
imp 8845 89
imp 1403 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 104
imp 8843 8855
all 8856
all 8857
all 8858
= 1626 1092
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 1090 8864
imp 8865 89
= 1626 1108
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 1106 8871
imp 8872 89
imp 8873 1544
imp 8874 89
imp 8875 89
imp 8866 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8873 471
imp 8885 89
imp 8886 89
imp 8866 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 104
imp 8884 8896
all 8897
all 8898
all 8899
all 8900
spec 1562 263 2138
spec 8901 256 8902
spec 8859 229 8903
spec 8820 127 8904
spec 8805 5 8905
spec 8791 0 8906
mp 8778 8907 2138
mp 8767 8908 2138
intro 8909
subst 8697 1 127 2138 2138
mp 8767 8910 8911
mp 1519 5275 8912
intro 8913
mp 8679 2138 8914
intro 8915
mp 5211 8759 8916
intro 8917
dne 8918
intro 8919
gen 8920
intro 8921
mp 8682 2138 8922
imp 1175 8679
all 8924
imp 1520 8925
imp 8925 1520
imp 8927 89
imp 8926 8928
imp 4913 6046
imp 8930 89
imp 8931 89
imp 415 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 192 8700
imp 8700 192
imp 8942 89
imp 8941 8943
imp 8944 89
imp 8940 8945
spec 8946 5 2138
mp 1455 8947 2138
mp 8927 2138 2138
intro 8949
intro 8950
mp 8929 8948 8951
intro 8952
dne 8953
imp 1149 8698
spec 8955 1 2138
mp 1354 8956 5765
intro 8957
gen 8958
mp 8925 8954 8959
mp 1520 5716 8960
imp 1470 8651
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
spec 8680 112 2138
mp 5797 8970 5799
subst 6080 1 0 2138 2138
mp 8969 8971 8972
intro 8973
mp 192 8961 8974
subst 192 59 17 5710 8975
intro 8976
mp 8683 8923 8977
intro 8978
intro 8979
mp 1500 2138 5812
intro 8981
dne 8982
mp 1498 8980 8983
intro 8984
mp 1497 2138 2138
intro 8986
intro 8987
mp 1500 2138 8988
intro 8989
dne 8990
mp 1497 8985 8991
intro 8992
mp 1501 2138 2138
intro 8994
intro 8995
mp 1503 2138 8996
intro 8997
dne 8998
mp 1501 8993 8999
intro 9000
mp 1455 2138 2138
intro 9002
intro 9003
mp 1503 2138 9004
intro 9005
dne 9006
mp 1455 9001 9007
intro 9008
mp 1504 9009 2138
mp 8686 2138 9010
intro 9011
gen 9012
mp 1506 2138 9013
intro 9014
dne 9015
mp 8667 2138 9016
intro 9017
gen 9018
mp 1509 8648 9019
intro 9020
dne 9021
intro 9022
gen 9023
intro 9024
gen 9025
mp 8272 8375 9026
gen 9027
gen 9028
gen 9029
mp 1607 8261 9030
intro 9031
= 0 59
= 0 1
imp 9034 89
imp 620 9035
spec 189 0 2138
spec 9036 59 9037
= 530 148
imp 9039 89
all 9040
imp 9041 89
imp 620 9042
imp 801 9043
spec 627 5 2138
spec 9044 1 9045
= 0 5
imp 9047 89
= 2 17
imp 9049 89
all 9050
imp 9051 89
imp 9035 620
imp 97 9053
spec 210 0 2138
spec 9054 5 9055
spec 97 5 2138
mp 9052 9056 9057
subst 191 0 5 2138 3467
mp 1519 2138 9059
intro 9060
mp 9048 9058 9061
mp 616 9046 9062
spec 9054 1 9055
mp 97 9064 4735
subst 191 0 1 2138 3467
mp 191 2138 9066
intro 9067
mp 9035 9065 9068
mp 620 9063 9069
mp 624 9038 9070
= 1 69
subst 9072 59 0 2138 7400
mp 9033 9071 9073
intro 9074
intro 9075
intro 9076
gen 9077
gen 9078
mp 1567 9032 9079
intro 9080
imp 465 7221
imp 9082 89
imp 9083 89
imp 6072 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
+ 112 127
= 9092 17
imp 9093 89
+ 17 127
= 9095 112
imp 9094 9096
+ 112 229
= 9098 17
imp 9099 89
+ 17 229
= 9101 112
imp 9100 9102
+ 127 256
= 9104 112
imp 9105 89
+ 112 256
= 9107 127
imp 9106 9108
= 113 127
imp 130 9110
imp 9111 7068
imp 9109 9112
= 783 127
imp 9114 89
+ 127 5
= 9116 229
imp 9115 9117
= 2741 127
imp 9119 89
= 128 229
imp 9120 9121
imp 9122 104
imp 9118 9123
all 9124
+ 256 5
= 9126 17
imp 9127 89
= 18 256
imp 9128 9129
= 5754 17
imp 9131 89
= 25 256
imp 9132 9133
imp 9134 104
imp 9130 9135
all 9136
all 9137
spec 1536 112 2138
spec 9138 17 9139
spec 9125 229 9140
spec 9113 127 9141
mp 9103 9142 2138
+ 127 229
= 9144 1
imp 9145 89
= 7236 127
imp 9146 9147
= 349 452
imp 9149 89
all 9150
imp 9151 89
+ 457 112
= 439 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9152 9158
imp 9159 89
= 169 1279
imp 9161 89
all 9162
imp 9163 89
+ 1284 17
= 1032 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9164 9170
imp 9171 89
imp 1292 104
imp 9172 9173
= 169 1193
imp 9175 89
all 9176
imp 9177 89
+ 1198 17
= 1015 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 9178 9184
imp 9185 89
imp 1206 104
imp 9186 9187
all 9188
= 7 3809
imp 9190 89
all 9191
imp 9192 89
+ 3814 5
= 1022 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 9201 104
imp 3822 9202
all 9203
all 9204
= 1394 424
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 423 9210
imp 9211 89
= 1394 247
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 245 9217
imp 9218 89
imp 9219 104
imp 9212 9220
all 9221
all 9222
all 9223
spec 919 432 2138
spec 9224 449 9225
spec 9205 263 9226
spec 9189 1 9227
spec 9174 17 9228
mp 465 9229 2138
mp 9160 9230 2138
imp 7237 89
imp 9232 7234
= 864 6059
imp 9234 89
all 9235
imp 9236 89
+ 6064 127
= 439 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9237 9243
imp 9244 89
= 349 4656
imp 9246 89
all 9247
imp 9248 89
+ 4661 112
= 1032 9250
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9249 9255
imp 9256 89
imp 4669 2769
imp 9257 9258
= 7 6491
imp 9260 89
all 9261
imp 9262 89
+ 6496 5
= 1015 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9263 9269
imp 9270 89
imp 9271 104
imp 6504 9272
all 9273
spec 9205 256 9226
spec 9274 5 9275
spec 9259 112 9276
mp 6072 9277 2138
mp 9245 9278 2138
subst 9233 5 112 9279 2138
subst 9148 1 17 9231 9280
mp 9097 9143 9281
intro 9282
mp 7220 2138 2138
intro 9284
intro 9285
mp 9082 2138 9286
intro 9287
dne 9288
mp 7220 9283 9289
intro 9290
mp 465 2138 2138
intro 9292
intro 9293
mp 9082 2138 9294
intro 9295
dne 9296
mp 465 9291 9297
intro 9298
mp 9083 2138 2138
intro 9300
intro 9301
mp 9085 2138 9302
intro 9303
dne 9304
mp 9083 9299 9305
intro 9306
mp 6072 2138 2138
intro 9308
intro 9309
mp 9085 2138 9310
intro 9311
dne 9312
mp 6072 9307 9313
intro 9314
mp 9086 9315 2138
mp 7067 2138 9316
intro 9317
gen 9318
mp 9088 2138 9319
intro 9320
dne 9321
mp 2623 2138 9322
intro 9323
gen 9324
mp 9091 2138 9325
intro 9326
dne 9327
intro 9328
mp 1543 2138 2138
intro 9330
intro 9331
mp 1545 2138 9332
intro 9333
dne 9334
mp 1543 9329 9335
intro 9336
mp 1115 2138 2138
intro 9338
intro 9339
mp 1545 2138 9340
intro 9341
dne 9342
mp 1115 9337 9343
intro 9344
mp 1546 2138 2138
intro 9346
intro 9347
mp 1548 2138 9348
intro 9349
dne 9350
mp 1546 9345 9351
intro 9352
mp 1099 2138 2138
intro 9354
intro 9355
mp 1548 2138 9356
intro 9357
dne 9358
mp 1099 9353 9359
intro 9360
mp 1549 9361 2138
mp 2559 2138 9362
intro 9363
gen 9364
mp 1551 2138 9365
intro 9366
dne 9367
mp 37 2138 9368
intro 9369
gen 9370
mp 1554 2138 9371
intro 9372
dne 9373
intro 9374
intro 9375
gen 9376
gen 9377
gen 9378
gen 9379
gen 9380
gen 9381
mp 1563 9081 9382
intro 9383
= 18 25
= 1541 13
= 112 5
imp 9386 9387
all 9388
spec 46 5 2138
spec 9389 1 9390
spec 44 17 9391
+ 112 17
= 9393 1
= 1 135
refl 25
law 9396
subst 9395 25 112 2138 9397
subst 9394 112 25 9398 2138
mp 9385 9392 9399
intro 9400
mp 115 2138 2138
mp 708 9401 9402
mp 104 2138 9403
intro 9404
= 17 112
= 135 1
= 9116 1
subst 9408 17 112 2138 2138
= 135 13
subst 9410 17 112 2138 9397
subst 9407 113 112 9409 9411
mp 708 9401 9412
intro 9413
imp 9110 89
all 9415
imp 9416 89
imp 700 7251
imp 924 9418
spec 214 17 2138
spec 9419 112 9420
spec 9415 5 2138
mp 1529 9422 2138
intro 9423
mp 9417 9421 9424
spec 130 1 2138
mp 114 9426 2138
intro 9427
mp 132 9425 9428
mp 9406 9414 9429
mp 104 2138 9430
intro 9431
mp 115 9405 9432
intro 9433
dne 9434
intro 9435
mp 1528 2138 2138
mp 1529 9436 9437
mp 104 2138 9438
intro 9439
= 135 113
spec 44 112 9391
= 133 1
= 1 9116
refl 113
law 9445
subst 9444 113 17 2138 9446
subst 9443 17 113 9447 2138
mp 9441 9442 9448
intro 9449
subst 9407 112 17 2138 2138
= 9116 13
subst 9452 112 17 2138 9446
subst 9408 25 17 9451 9453
mp 114 9450 9454
intro 9455
imp 5261 2569
imp 2749 9457
spec 214 112 2138
spec 9458 17 9459
spec 130 5 2138
mp 1527 9461 2138
intro 9462
mp 132 9460 9463
spec 9415 1 2138
mp 708 9465 2138
intro 9466
mp 9417 9464 9467
mp 2559 9456 9468
intro 9469
mp 708 9470 9402
mp 104 2138 9471
intro 9472
mp 104 2138 9449
intro 9474
mp 115 9473 9475
intro 9476
dne 9477
mp 104 2138 9478
intro 9479
mp 1528 9440 9480
intro 9481
dne 9482
intro 9483
intro 9484
gen 9485
gen 9486
gen 9487
gen 9488
mp 1537 9384 9489
intro 9490
subst 4744 1 0 2138 4842
mul0 5
law 9493
subst 5711 0 1 9492 9494
mp 1517 2138 9495
intro 9496
intro 9497
gen 9498
gen 9499
mp 1526 9491 9500
intro 9501
= 64 0
subst 2763 5 0 2138 2785
spec 49 1 2138
subst 9503 0 5 9504 9505
mp 1517 2138 9506
intro 9507
intro 9508
gen 9509
gen 9510
mp 1523 9502 9511
intro 9512
imp 6092 89
imp 6172 6514
imp 9515 89
imp 9516 89
imp 6152 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 6172 7572
imp 9526 89
imp 9527 89
imp 7556 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
spec 1355 112 2138
mp 5797 9536 5799
imp 6512 7600
imp 9538 89
imp 9539 89
imp 6489 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 6686 7718
imp 9549 89
imp 9550 89
imp 6663 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 7741 6478
imp 9560 89
imp 9561 89
imp 415 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 6512 7754
imp 9571 89
imp 9572 89
imp 9570 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
spec 9557 5 2138
spec 9576 1 2138
imp 5348 7793
imp 9581 89
imp 9582 89
imp 7785 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 4060 9591
all 9592
imp 9593 89
imp 7778 9594
imp 9595 89
imp 9596 89
imp 7771 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
spec 6150 112 2138
imp 1430 7847
imp 9604 89
imp 9605 89
imp 2586 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 1387 9614
all 9615
imp 9616 89
imp 7556 9617
imp 9618 89
imp 9619 89
imp 7831 9620
imp 9621 89
spec 9600 17 2138
imp 5348 7885
imp 9624 89
imp 9625 89
imp 1582 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 6544 9634
spec 9635 1 2138
mp 6112 9636 7915
intro 9637
gen 9638
mp 9616 7869 9639
intro 9640
mp 9619 7868 9641
intro 9642
mp 9622 9623 9643
intro 9644
mp 9602 9603 9645
intro 9646
mp 6152 2138 9647
mp 6172 2138 2138
mp 6513 9649 8023
intro 9650
mp 9516 9648 9651
intro 9652
mp 9519 9580 9653
intro 9654
mp 9578 9579 9655
intro 9656
intro 9657
mp 9526 2138 8035
intro 9659
dne 9660
mp 7571 9658 9661
intro 9662
intro 9649
intro 9664
mp 9526 2138 9665
intro 9666
dne 9667
mp 6172 9663 9668
intro 9669
mp 9527 2138 2138
intro 9671
intro 9672
mp 9529 2138 9673
intro 9674
dne 9675
mp 9527 9670 9676
intro 9677
mp 9529 2138 8057
intro 9679
dne 9680
mp 7556 9678 9681
intro 9682
mp 9530 9683 2138
mp 9559 2138 9684
intro 9685
gen 9686
mp 9532 2138 9687
intro 9688
dne 9689
mp 9548 2138 9690
intro 9691
gen 9692
mp 9535 9537 9693
intro 9694
dne 9695
intro 9696
mp 1356 2138 2138
intro 9698
intro 9699
mp 1358 2138 9700
intro 9701
dne 9702
mp 1356 9697 9703
intro 9704
mp 1358 2138 8087
intro 9706
dne 9707
mp 1350 9705 9708
intro 9709
mp 1359 2138 2138
intro 9711
intro 9712
mp 1361 2138 9713
intro 9714
dne 9715
mp 1359 9710 9716
intro 9717
mp 1361 2138 8103
intro 9719
dne 9720
mp 415 9718 9721
intro 9722
mp 1362 9723 2138
mp 9525 2138 9724
intro 9725
gen 9726
mp 1364 2138 9727
intro 9728
dne 9729
mp 9514 2138 9730
intro 9731
gen 9732
mp 1367 2138 9733
intro 9734
dne 9735
intro 9736
gen 9737
gen 9738
gen 9739
gen 9740
gen 9741
mp 1516 9513 9742
intro 9743
mp 1316 2138 2138
intro 9745
intro 9746
mp 1318 2138 9747
intro 9748
dne 9749
mp 1316 8213 9750
intro 9751
mp 1318 2138 8224
intro 9753
dne 9754
mp 1261 9752 9755
intro 9756
mp 1319 2138 2138
intro 9758
intro 9759
mp 1321 2138 9760
intro 9761
dne 9762
mp 1319 9757 9763
intro 9764
mp 1321 2138 8103
intro 9766
dne 9767
mp 415 9765 9768
intro 9769
mp 1322 9770 2138
mp 8130 2138 9771
intro 9772
gen 9773
mp 1324 2138 9774
intro 9775
dne 9776
mp 8129 2138 9777
intro 9778
gen 9779
mp 1327 2138 9780
intro 9781
dne 9782
intro 9783
gen 9784
gen 9785
gen 9786
gen 9787
mp 1334 9744 9788
intro 9789
imp 1368 89
all 9791
imp 9792 89
imp 1245 9793
all 9794
imp 1328 89
all 9796
imp 9797 89
ind 1245
spec 9796 51 2138
imp 419 4691
all 9801
imp 9802 89
imp 415 9803
imp 9804 89
imp 9805 89
imp 415 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
= 1015 441
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 438 9819
imp 9820 89
= 1015 458
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
imp 456 9826
imp 9827 89
imp 9828 471
imp 9829 89
imp 9830 89
imp 9821 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 501
imp 9840 89
imp 9841 89
imp 431 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 419 9850
all 9851
imp 9852 89
imp 415 9853
imp 9854 89
imp 9855 89
imp 415 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
all 9864
spec 528 17 2138
spec 9865 5 9866
spec 9814 1 9867
mp 526 9800 9868
intro 9869
mp 9798 9799 9870
imp 5897 89
all 9872
imp 9873 89
imp 1126 89
all 9875
imp 2153 1489
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 3665 471
imp 9888 89
imp 9889 89
imp 2374 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
all 9901
= 1032 265
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 262 9907
imp 9908 89
= 1032 281
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 279 9914
imp 9915 89
imp 9916 471
imp 9917 89
imp 9918 89
imp 9909 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
all 9930
all 9931
spec 611 127 2138
spec 9932 112 9933
spec 9902 17 9934
spec 9887 5 9935
imp 6126 89
all 9937
imp 9938 89
spec 9937 59 2138
= 2564 1370
imp 9941 89
all 9942
imp 9943 89
+ 1375 229
= 17 9945
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 9944 9950
imp 9951 89
imp 9952 1444
imp 9953 89
imp 9954 89
imp 415 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
* 229 112
s 9964
+ 9965 1
= 9966 6095
imp 9967 89
all 9968
imp 9969 89
+ 6100 9964
= 17 9971
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 9970 9976
imp 9977 89
imp 9978 6115
imp 9979 89
imp 9980 89
imp 415 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 1497 9989
imp 9963 9990
= 1129 6527
imp 9992 89
all 9993
imp 9994 89
+ 6532 1127
= 17 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9995 10001
imp 10002 89
imp 10003 6547
imp 10004 89
imp 10005 89
imp 415 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 6080 10014
imp 6057 10015
all 10016
imp 1014 5443
all 10018
imp 10019 89
imp 1010 10020
imp 10021 89
imp 10022 89
imp 415 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 1149 5443
all 10032
imp 10033 89
imp 1145 10034
imp 10035 89
imp 10036 89
imp 415 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 1303 10045
imp 10031 10046
all 10047
all 10048
* 1033 1722
s 10050
= 7 10051
imp 10052 89
all 10053
imp 10054 89
* 1 10051
+ 10056 5
= 1808 10057
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 10055 10062
imp 10063 89
imp 10064 471
imp 10065 89
imp 10066 89
imp 2263 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 501
imp 10076 89
imp 10077 89
imp 431 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 1014 10086
all 10087
imp 10088 89
imp 1010 10089
imp 10090 89
imp 10091 89
imp 415 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
= 7 6214
imp 10101 89
all 10102
imp 10103 89
+ 6219 5
= 1015 10105
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 10104 10110
imp 10111 89
imp 10112 471
imp 10113 89
imp 10114 89
imp 1190 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 1149 10086
all 10124
imp 10125 89
imp 1145 10126
imp 10127 89
imp 10128 89
imp 415 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10123 10137
imp 10100 10138
all 10139
all 10140
all 10141
= 1815 1024
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 1021 10147
imp 10148 89
= 1815 1041
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 1039 10154
imp 10155 89
imp 10156 471
imp 10157 89
imp 10158 89
imp 10149 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 501
imp 10168 89
imp 10169 89
imp 431 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 1014 10178
all 10179
imp 10180 89
imp 1010 10181
imp 10182 89
imp 10183 89
imp 415 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
= 1022 1092
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
imp 1090 10197
imp 10198 89
= 1022 1108
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
imp 1106 10204
imp 10205 89
imp 10206 471
imp 10207 89
imp 10208 89
imp 10199 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 1149 10178
all 10218
imp 10219 89
imp 1145 10220
imp 10221 89
imp 10222 89
imp 415 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10217 10231
imp 10192 10232
all 10233
all 10234
all 10235
all 10236
spec 1170 229 2138
spec 10237 127 10238
spec 10142 112 10239
spec 10049 17 10240
spec 10017 5 10241
spec 9991 1 10242
mp 1084 10243 2138
mp 1126 10244 2138
mp 1163 9940 10245
intro 10246
mp 9939 2138 10247
intro 10248
gen 10249
mp 9876 9936 10250
intro 10251
dne 10252
mp 9874 2138 10253
intro 10254
gen 10255
mp 1244 2138 10256
intro 10257
dne 10258
intro 10259
gen 10260
mp 9795 9871 10261
gen 10262
gen 10263
gen 10264
mp 1249 9790 10265
intro 10266
* 229 127
s 10268
+ 10269 1
= 10270 6095
imp 10271 89
all 10272
imp 10273 89
+ 6100 10268
= 17 10275
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 10274 10280
imp 10281 89
imp 10282 6115
imp 10283 89
imp 10284 89
imp 415 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
* 256 229
s 10294
+ 10295 1
= 10296 6527
imp 10297 89
all 10298
imp 10299 89
+ 6532 10294
= 17 10301
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10300 10306
imp 10307 89
imp 10308 6547
imp 10309 89
imp 10310 89
imp 415 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
= 169 1277
imp 10320 89
all 10321
imp 10322 89
imp 387 577
imp 10323 10324
all 10325
all 10326
imp 10327 89
imp 10308 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
= 169 1191
imp 10336 89
all 10337
imp 10338 89
imp 834 577
imp 10339 10340
all 10341
all 10342
imp 10343 89
imp 6574 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
= 432 971
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 969 10357
imp 10358 89
imp 10359 577
imp 963 10360
all 10361
all 10362
imp 10363 89
imp 959 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
all 10372
all 10373
spec 994 5 2138
spec 10374 1 10375
spec 992 255 10376
spec 10352 685 10377
* 263 256
s 10379
+ 10380 1
= 10381 6561
imp 10382 89
all 10383
imp 10384 89
+ 6566 10379
= 17 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 10385 10391
imp 10392 89
imp 10393 6581
imp 10394 89
imp 10395 89
imp 415 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
* 449 263
s 10405
+ 10406 1
s 1277
* 10408 5
s 10409
= 10407 10410
imp 10411 89
all 10412
imp 10413 89
* 1 10410
+ 10415 10405
= 17 10416
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 10414 10421
imp 10422 89
= 7 1191
imp 10424 89
all 10425
imp 10426 89
imp 10427 5521
all 10428
imp 10429 89
imp 10423 10430
imp 10431 89
imp 10432 89
imp 415 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
= 112 408
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 406 10446
imp 10447 89
= 112 10386
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10385 10453
imp 10454 89
= 256 493
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 491 10460
imp 10461 89
imp 10462 89
imp 5432 10463
imp 10464 89
imp 10465 89
imp 8193 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 6578 10474
all 10475
imp 10476 89
imp 10455 10477
imp 10478 89
imp 10479 89
imp 10448 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
spec 10439 5 2138
spec 10483 1 2138
= 530 1471
imp 10488 89
all 10489
imp 10490 89
= 530 450
imp 10492 89
all 10493
imp 10494 89
* 51 127
s 10496
= 7 10497
imp 10498 89
all 10499
imp 10500 89
* 1 10497
+ 10502 5
= 229 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10501 10508
imp 10509 89
imp 10510 8157
imp 10495 10511
spec 10326 0 2138
spec 10512 51 10513
spec 534 256 2138
mp 10491 10514 10515
mp 7831 10516 2138
mp 415 2138 10517
mp 10308 2138 2138
= 1 263
imp 10520 89
imp 5348 7847
imp 10522 89
imp 10523 89
imp 2586 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 5432 7885
imp 10532 89
imp 10533 89
imp 1582 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 4170 10542
spec 10543 1 2138
mp 4060 10544 2138
* 255 229
s 10546
= 169 10547
imp 10548 89
all 10549
imp 10550 89
* 1 10547
+ 10552 17
= 256 10553
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
imp 10551 10558
imp 10559 89
= 169 7307
imp 10561 89
all 10562
imp 10563 89
+ 7312 17
= 1722 10565
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
imp 10564 10570
imp 10571 89
imp 10572 5424
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
* 1335 229
s 10581
= 484 10582
imp 10583 89
all 10584
imp 10585 89
* 1 10582
+ 10587 69
= 256 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10586 10593
imp 10594 89
imp 10595 89
imp 10580 10596
imp 10597 89
imp 10598 89
imp 10560 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
= 169 275
imp 10608 89
all 10609
imp 10610 89
+ 280 17
= 263 10612
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 10611 10617
imp 10618 89
* 1471 1722
s 10620
= 169 10621
imp 10622 89
all 10623
imp 10624 89
* 1 10621
+ 10626 17
= 1808 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10625 10632
imp 10633 89
imp 10634 5502
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
* 1130 256
s 10643
= 484 10644
imp 10645 89
all 10646
imp 10647 89
* 1 10644
+ 10649 69
= 263 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10648 10655
imp 10656 89
imp 10657 89
imp 10642 10658
imp 10659 89
imp 10660 89
imp 10619 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
= 349 10547
imp 10670 89
all 10671
imp 10672 89
+ 10552 112
= 256 10674
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10673 10679
imp 10680 89
s 148
+ 10682 1
= 10683 10582
imp 10684 89
all 10685
imp 10686 89
+ 10587 148
= 256 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10687 10693
imp 10694 89
imp 10695 89
imp 10580 10696
imp 10697 89
imp 10698 89
imp 10681 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
spec 10667 5 2138
spec 10702 1 2138
= 349 1191
imp 10707 89
all 10708
imp 10709 89
= 864 1033
imp 10711 89
all 10712
imp 10713 89
= 7 10547
imp 10715 89
all 10716
imp 10717 89
+ 10552 5
= 256 10719
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10718 10724
imp 10725 89
imp 2622 10726
imp 10714 10727
= 169 1404
imp 10729 89
all 10730
imp 10731 89
imp 2663 834
imp 10732 10733
all 10734
spec 10735 17 2138
spec 10728 5 10736
mp 10710 10737 2138
mp 2586 10738 2138
mp 431 2138 10739
mp 5348 2138 2138
+ 485 1
= 10742 1191
imp 10743 89
all 10744
imp 10745 89
+ 1335 1
= 10747 1033
imp 10748 89
all 10749
imp 10750 89
* 1335 263
s 10752
= 7 10753
imp 10754 89
all 10755
imp 10756 89
* 1 10753
+ 10758 5
= 449 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
imp 10757 10764
imp 10765 89
= 7 10582
imp 10767 89
all 10768
imp 10769 89
+ 10587 5
= 256 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10770 10776
imp 10777 89
imp 10766 10778
imp 10751 10779
spec 10735 168 2138
spec 10780 59 10781
= 349 439
imp 10783 89
all 10784
imp 10785 89
= 10747 6
imp 10787 89
all 10788
imp 10789 89
imp 2738 10790
spec 175 168 2138
spec 10791 432 10792
mp 10786 10793 2138
mp 10746 10782 10794
mp 7846 10795 2138
mp 500 10741 10796
intro 10797
mp 5350 10740 10798
intro 10799
mp 5353 10706 10800
intro 10801
mp 10704 10705 10802
intro 10803
intro 10804
mp 7846 2138 2138
intro 10806
intro 10807
mp 10522 2138 10808
intro 10809
dne 10810
mp 7846 10805 10811
intro 10812
intro 10741
intro 10814
mp 10522 2138 10815
intro 10816
dne 10817
mp 5348 10813 10818
intro 10819
mp 10523 2138 2138
intro 10821
intro 10822
mp 10525 2138 10823
intro 10824
dne 10825
mp 10523 10820 10826
intro 10827
mp 2586 2138 2138
intro 10829
intro 10830
mp 10525 2138 10831
intro 10832
dne 10833
mp 2586 10828 10834
intro 10835
mp 10526 10836 2138
mp 10669 2138 10837
intro 10838
gen 10839
mp 10528 2138 10840
intro 10841
dne 10842
mp 10607 2138 10843
intro 10844
gen 10845
mp 10531 10545 10846
intro 10847
dne 10848
intro 10849
= 8 449
imp 10851 89
all 10852
imp 10853 89
spec 209 263 5262
spec 642 263 5264
mp 6544 10856 2138
mp 10854 10855 10857
mp 10521 10858 2138
mp 4060 10850 10859
mp 5359 2138 10860
intro 10861
= 169 359
imp 10863 89
all 10864
imp 10865 89
+ 364 17
= 256 10867
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 10866 10872
imp 10873 89
* 485 229
s 10875
= 484 10876
imp 10877 89
all 10878
imp 10879 89
* 1 10876
+ 10881 69
= 256 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10880 10887
imp 10888 89
imp 10889 89
imp 5432 10890
imp 10891 89
imp 10892 89
imp 10874 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
subst 4744 1 263 2138 4842
+ 450 1
* 1277 112
s 10904
= 10903 10905
imp 10906 89
all 10907
imp 10908 89
* 1 10905
+ 10910 449
= 127 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10909 10916
imp 10917 89
* 449 5
s 10919
+ 10920 1
* 10408 112
s 10922
= 10921 10923
imp 10924 89
all 10925
imp 10926 89
* 1 10923
+ 10928 10919
= 127 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10927 10934
imp 10935 89
imp 10936 89
imp 7287 10937
imp 10938 89
imp 10939 89
imp 10918 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
* 1191 127
s 10946
= 169 10947
imp 10948 89
all 10949
imp 10950 89
* 1 10947
+ 10952 17
= 229 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10951 10958
imp 10959 89
* 1404 1394
s 10961
= 169 10962
imp 10963 89
all 10964
imp 10965 89
* 1 10962
+ 10967 17
= 1626 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10966 10973
imp 10974 89
imp 10975 5340
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
s 1191
* 10984 127
s 10985
= 484 10986
imp 10987 89
all 10988
imp 10989 89
* 1 10986
+ 10991 69
= 229 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 10990 10997
imp 10998 89
imp 10999 89
imp 10983 11000
imp 11001 89
imp 11002 89
imp 10960 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
spec 11009 256 2138
* 450 17
s 11011
= 7099 11012
imp 11013 89
all 11014
imp 11015 89
* 1 11012
+ 11017 263
= 112 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
imp 11016 11023
imp 11024 89
+ 5 263
= 11026 1
imp 11027 89
+ 1 263
= 11029 5
imp 11028 11030
imp 11031 89
imp 1048 11032
imp 11033 89
imp 11034 89
imp 6678 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
* 6559 17
s 11044
= 10381 11045
imp 11046 89
all 11047
imp 11048 89
* 1 11045
+ 11050 10379
= 112 11051
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 11049 11056
imp 11057 89
imp 11058 89
imp 11043 11059
imp 11060 89
imp 11061 89
imp 11025 11062
imp 11063 89
spec 10943 229 2138
* 450 127
s 11066
= 7099 11067
imp 11068 89
all 11069
imp 11070 89
* 1 11067
+ 11072 263
= 229 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 11071 11078
imp 11079 89
= 10903 450
imp 11081 89
all 11082
imp 11083 89
+ 1277 1
= 11085 1277
imp 11086 89
all 11087
imp 11088 89
* 1277 229
s 11090
= 7 11091
imp 11092 89
all 11093
imp 11094 89
* 1 11091
+ 11096 5
= 256 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11095 11102
imp 11103 89
= 7 10905
imp 11105 89
all 11106
imp 11107 89
+ 10910 5
= 127 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 11108 11114
imp 11115 89
imp 11104 11116
imp 11089 11117
imp 834 238
imp 10339 11119
all 11120
spec 11121 263 2138
spec 11118 256 11122
spec 92 1471 2138
mp 11084 11123 11124
mp 11080 11125 2138
mp 11025 2138 11126
mp 11043 2138 2138
mp 11058 11128 2138
intro 11129
mp 11061 11127 11130
intro 11131
mp 11064 11065 11132
intro 11133
mp 10945 11010 11134
intro 11135
subst 10901 263 1 10902 11136
mp 5359 2138 11137
intro 11138
mp 10521 10862 11139
intro 11140
dne 11141
intro 11142
gen 11143
mp 6546 10519 11144
intro 11145
mp 10310 10518 11146
intro 11147
mp 10313 10487 11148
intro 11149
mp 10485 10486 11150
intro 11151
intro 11152
mp 10327 2138 2138
intro 11154
intro 11155
mp 10329 2138 11156
intro 11157
dne 11158
mp 10327 11153 11159
intro 11160
intro 10519
intro 11162
mp 10329 2138 11163
intro 11164
dne 11165
mp 10308 11161 11166
intro 11167
mp 10330 11168 2138
mp 10441 2138 11169
intro 11170
gen 11171
mp 10332 2138 11172
intro 11173
dne 11174
mp 10404 2138 11175
intro 11176
gen 11177
mp 10335 10378 11178
intro 11179
dne 11180
intro 11181
mp 1072 2138 2138
intro 11183
intro 11184
mp 1074 2138 11185
intro 11186
dne 11187
mp 1072 11182 11188
intro 11189
mp 1010 2138 2138
intro 11191
intro 11192
mp 1074 2138 11193
intro 11194
dne 11195
mp 1010 11190 11196
intro 11197
mp 1075 2138 2138
intro 11199
intro 11200
mp 1077 2138 11201
intro 11202
dne 11203
mp 1075 11198 11204
intro 11205
mp 1077 2138 8103
intro 11207
dne 11208
mp 415 11206 11209
intro 11210
mp 1078 11211 2138
mp 10319 2138 11212
intro 11213
gen 11214
mp 1080 2138 11215
intro 11216
dne 11217
mp 10293 2138 11218
intro 11219
gen 11220
mp 1083 2138 11221
intro 11222
dne 11223
intro 11224
intro 11225
gen 11226
gen 11227
gen 11228
gen 11229
gen 11230
gen 11231
mp 1171 10267 11232
intro 11233
imp 700 659
imp 620 11235
all 11236
+ 229 17
+ 11238 1
= 11239 5
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 11237 11244
imp 11245 89
imp 11246 89
imp 620 11247
imp 11248 89
imp 11249 89
all 11250
+ 256 112
+ 11252 1
= 11253 5
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 662 11258
imp 11259 89
imp 11260 89
imp 620 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
spec 672 113 2138
spec 11266 5 11267
imp 2663 577
imp 2636 11269
all 11270
all 11271
imp 11272 89
imp 1010 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 978 931
imp 963 11282
all 11283
all 11284
imp 11285 89
all 11286
imp 5261 659
imp 620 11288
all 11289
imp 2663 931
imp 2636 11291
all 11292
all 11293
imp 11294 89
all 11295
imp 11296 89
imp 5758 11297
imp 11290 11298
imp 620 11299
= 7899 5
imp 11301 89
all 11302
imp 11303 89
imp 2692 931
imp 819 11305
all 11306
all 11307
imp 11308 89
all 11309
imp 11310 89
imp 11304 11311
imp 662 11312
imp 620 11313
all 11314
= 1032 827
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 825 11320
imp 11321 89
imp 11322 931
imp 819 11323
all 11324
all 11325
imp 11326 89
all 11327
imp 11328 89
imp 7908 11329
imp 662 11330
imp 620 11331
all 11332
all 11333
spec 944 127 2138
spec 11334 112 11335
spec 11315 17 11336
spec 11300 1 11337
mp 620 11338 2138
mp 11237 11339 2138
= 2741 11238
imp 11341 89
all 11342
imp 11343 89
= 5754 11252
imp 11345 89
all 11346
imp 11347 89
imp 11257 5758
imp 11348 11349
= 7899 17
imp 11351 89
all 11352
imp 11353 89
imp 108 11304
imp 11354 11355
all 11356
spec 125 127 2138
spec 11357 9116 11358
spec 11350 1 11359
= 9116 9116
spec 11342 5 2138
refl 9116
law 11363
mp 11361 11362 11364
intro 11365
mp 11344 11360 11366
mp 11243 11367 2138
mp 2749 11340 11368
imp 2692 577
imp 2677 11370
all 11371
all 11372
imp 11373 89
imp 9952 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
* 273 112
s 11383
= 864 11384
imp 11385 89
all 11386
imp 11387 89
* 1 11384
+ 11389 127
= 5 11390
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 11388 11395
imp 11396 89
= 127 380
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 378 11402
imp 11403 89
= 112 380
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 378 11409
imp 11410 89
imp 11404 11411
imp 2636 11412
all 11413
all 11414
imp 11415 89
imp 11397 11416
imp 11417 89
imp 11418 89
all 11419
imp 5261 743
imp 620 11421
all 11422
= 8 256
imp 11424 89
all 11425
imp 11426 89
imp 11427 805
imp 620 11428
all 11429
* 1100 127
s 11431
= 169 11432
imp 11433 89
all 11434
imp 11435 89
* 1 11432
+ 11437 17
= 5 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11436 11443
imp 11444 89
= 229 827
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 825 11450
imp 11451 89
imp 11452 841
imp 2677 11453
all 11454
all 11455
imp 11456 89
imp 11445 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 655 11462
imp 11430 11463
imp 801 11464
imp 655 704
imp 620 11466
all 11467
= 5 10867
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 10866 11473
imp 11474 89
= 256 971
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 969 11480
imp 11481 89
= 112 971
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 969 11487
imp 11488 89
imp 11482 11489
imp 819 11490
all 11491
all 11492
imp 11493 89
imp 11475 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 700 11499
imp 11468 11500
imp 696 11501
all 11502
spec 857 1 2138
spec 856 5 11504
spec 11503 112 11505
spec 11465 17 11506
mp 616 11507 2138
mp 11423 11508 2138
= 11253 17
imp 11510 89
all 11511
imp 11512 89
= 113 11252
imp 11514 89
all 11515
imp 11516 89
+ 263 127
= 128 11518
imp 11519 89
all 11520
imp 11521 89
+ 11518 1
= 11523 5
imp 11524 89
all 11525
imp 11526 89
imp 11527 924
imp 11522 11528
spec 2752 11238 2753
spec 11529 5 11530
= 9101 11238
spec 11515 229 2138
= 113 1541
spec 15 17 2138
spec 11534 229 11535
mp 11532 11533 11536
intro 11537
mp 11517 11531 11538
mp 11513 11539 2138
mp 117 11509 11540
= 169 432
imp 11542 89
all 11543
imp 11544 89
* 168 439
s 11546
= 7 11547
imp 11548 89
all 11549
imp 11550 89
* 1 11547
+ 11552 5
= 1032 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11551 11558
imp 11559 89
imp 11560 577
imp 11545 11561
all 11562
all 11563
imp 11564 89
imp 4056 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
spec 11571 1 2138
imp 2663 11411
imp 2636 11575
all 11576
all 11577
imp 11578 89
imp 11397 11579
imp 11580 89
spec 11377 17 2138
mp 11397 2138 2138
= 229 325
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 323 11588
imp 11589 89
= 127 325
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 323 11595
imp 11596 89
imp 11590 11597
imp 2673 11598
= 229 971
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 969 11604
imp 11605 89
imp 11482 11606
imp 11545 11607
all 11608
spec 11609 5 2138
spec 11599 1 11610
mp 2636 11611 2138
imp 2389 11590
imp 2673 11613
imp 11560 11482
imp 11545 11615
all 11616
spec 11617 5 2138
spec 11614 1 11618
mp 2636 11619 2138
mp 2663 11620 2138
mp 11404 11612 11621
intro 11622
intro 11623
gen 11624
gen 11625
mp 11578 11583 11626
intro 11627
mp 11581 11582 11628
intro 11629
mp 11379 11574 11630
intro 11631
intro 11632
mp 11415 2138 2138
intro 11634
intro 11635
mp 11417 2138 11636
intro 11637
dne 11638
mp 11415 11633 11639
intro 11640
intro 11583
intro 11642
mp 11417 2138 11643
intro 11644
dne 11645
mp 11397 11641 11646
intro 11647
mp 11418 11648 2138
mp 11573 2138 11649
intro 11650
gen 11651
mp 11420 11541 11652
intro 11653
dne 11654
mp 11382 2138 11655
intro 11656
gen 11657
mp 11287 11369 11658
intro 11659
dne 11660
intro 11661
mp 11243 2138 2138
intro 11663
intro 11664
mp 11245 2138 11665
intro 11666
dne 11667
mp 11243 11662 11668
intro 11669
mp 11237 2138 2138
intro 11671
intro 11672
mp 11245 2138 11673
intro 11674
dne 11675
mp 11237 11670 11676
intro 11677
mp 11246 2138 2138
intro 11679
intro 11680
mp 11248 2138 11681
intro 11682
dne 11683
mp 11246 11678 11684
intro 11685
mp 620 2138 2138
intro 11687
intro 11688
mp 11248 2138 11689
intro 11690
dne 11691
mp 620 11686 11692
intro 11693
mp 11249 11694 2138
mp 11281 2138 11695
intro 11696
gen 11697
mp 11251 11268 11698
intro 11699
dne 11700
gen 11701
gen 11702
gen 11703
gen 11704
mp 995 11234 11705
intro 11706
imp 978 11411
imp 357 11708
all 11709
all 11710
imp 11711 89
all 11712
imp 11713 89
imp 655 11714
all 11715
= 25 17
imp 11717 89
all 11718
imp 11719 89
spec 11715 5 2138
spec 92 5 2138
mp 11720 11721 11722
intro 11723
= 169 255
imp 11725 89
all 11726
imp 11727 89
imp 11728 11708
all 11729
all 11730
imp 11731 89
all 11732
imp 11733 89
imp 317 11734
imp 11715 11735
all 11736
imp 4721 932
all 11738
all 11739
imp 11740 89
all 11741
imp 11742 89
imp 9052 11743
ind 11715
= 0 570
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 559 11750
imp 11751 89
imp 387 11752
imp 4721 11753
all 11754
all 11755
spec 11741 0 2138
= 169 17
imp 11758 89
all 11759
imp 11760 89
spec 181 5 2138
= 349 0
imp 11763 89
all 11764
imp 11765 89
imp 97 4727
imp 11766 11767
= 864 17
imp 11769 89
all 11770
imp 11771 89
imp 108 2738
imp 11772 11773
all 11774
spec 125 6 2138
spec 11775 0 11776
spec 11768 5 11777
mp 4721 11778 2138
mp 9052 11779 9057
mp 11761 11762 11780
intro 11781
dne 11782
intro 11783
intro 11784
gen 11785
gen 11786
mp 11756 11757 11787
intro 11788
intro 11789
mp 11744 11745 11790
mp 655 2138 2138
= 169 273
imp 11793 89
all 11794
imp 11795 89
imp 2663 841
imp 11796 11797
all 11798
all 11799
imp 11800 89
all 11801
imp 11802 89
imp 332 89
all 11804
imp 978 89
all 11806
imp 11807 89
= 432 570
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 559 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
all 11818
spec 587 229 2138
spec 11819 127 11820
spec 11808 5 11821
= 169 1100
imp 11823 89
all 11824
imp 11825 89
imp 2692 11489
imp 11826 11827
all 11828
all 11829
imp 11830 89
all 11831
imp 11832 89
= 5 10553
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 10551 11838
imp 11839 89
imp 11606 11489
imp 963 11841
all 11842
all 11843
imp 11844 89
imp 11840 11845
imp 11846 89
imp 11847 89
all 11848
= 530 229
imp 11850 89
all 11851
imp 11852 89
= 59 256
imp 11854 89
all 11855
imp 11856 89
imp 5261 11857
imp 620 11858
all 11859
= 5 10612
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 10611 11865
imp 11866 89
= 256 2656
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 2654 11872
imp 11873 89
= 112 2656
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 2654 11879
imp 11880 89
imp 11874 11881
imp 2636 11882
all 11883
all 11884
imp 11885 89
imp 11867 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 5261 11891
imp 11860 11892
imp 11853 11893
= 530 256
imp 11895 89
all 11896
imp 11897 89
= 59 263
imp 11899 89
all 11900
imp 11901 89
imp 655 11902
imp 620 11903
all 11904
= 5 1575
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 1573 11910
imp 11911 89
= 263 2685
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 2683 11917
imp 11918 89
= 112 2685
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 2683 11924
imp 11925 89
imp 11919 11926
imp 819 11927
all 11928
all 11929
imp 11930 89
imp 11912 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11427 11936
imp 11905 11937
imp 11898 11938
all 11939
= 449 827
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 825 11945
imp 11946 89
imp 11947 841
imp 819 11948
all 11949
all 11950
imp 11951 89
imp 815 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 655 11957
imp 808 11958
imp 801 11959
all 11960
all 11961
spec 857 5 2138
spec 11962 112 11963
spec 11940 17 11964
spec 11894 1 11965
mp 696 11966 2138
= 8 263
imp 11968 89
all 11969
imp 11970 89
imp 11971 11857
imp 620 11972
spec 11973 1 2138
mp 620 11974 2138
= 128 256
imp 11976 89
all 11977
imp 11978 89
= 25 229
imp 11980 89
all 11981
imp 11982 89
imp 2749 108
imp 11983 11984
spec 125 1 2138
spec 124 112 11986
spec 11985 229 11987
mp 700 11988 2138
mp 11979 11989 2138
mp 11427 11975 11990
intro 11991
intro 11992
gen 11993
mp 707 11967 11994
= 7899 127
imp 11996 89
all 11997
imp 11998 89
= 25 449
imp 12000 89
all 12001
imp 12002 89
imp 7908 108
imp 12003 12004
spec 124 256 11986
spec 12005 112 12006
imp 2622 10854
= 8 432
imp 12009 89
all 12010
imp 12011 89
imp 2663 12012
all 12013
= 439 570
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 559 12019
imp 12020 89
= 8 439
imp 12022 89
all 12023
imp 12024 89
imp 12021 12025
all 12026
all 12027
spec 862 256 2138
spec 12028 229 12029
spec 12014 17 12030
spec 12008 1 12031
mp 332 12032 2138
mp 11971 12007 12033
mp 11999 12034 2138
mp 700 11995 12035
= 169 1471
imp 12037 89
all 12038
imp 12039 89
imp 11560 11881
imp 12040 12041
all 12042
all 12043
imp 12044 89
all 12045
imp 12046 89
spec 12045 1 2138
= 5 229
imp 12049 89
= 349 263
imp 12051 89
all 12052
imp 12053 89
= 256 2161
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 2159 12059
imp 12060 89
= 127 2161
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
imp 2159 12066
imp 12067 89
imp 12061 12068
imp 12054 12069
= 229 2685
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 2683 12075
imp 12076 89
imp 11919 12077
imp 2677 12078
all 12079
spec 12080 5 2138
spec 12070 1 12081
mp 963 12082 2138
= 7 3306
imp 12084 89
all 12085
imp 12086 89
+ 3311 5
= 1032 12088
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
imp 12087 12093
imp 12094 89
imp 12095 12061
imp 12054 12096
* 168 1032
s 12098
= 7 12099
imp 12100 89
all 12101
imp 12102 89
* 1 12099
+ 12104 5
= 1015 12105
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 12103 12110
imp 12111 89
imp 12112 11919
imp 2677 12113
all 12114
spec 12115 5 2138
spec 12097 1 12116
mp 963 12117 2138
mp 2692 12118 2138
mp 11606 12083 12119
intro 12120
imp 9133 89
all 12122
imp 12123 89
imp 2769 89
imp 12125 4727
imp 121 12126
spec 210 5 2138
spec 12127 229 12128
= 349 6
imp 12130 89
all 12131
imp 12132 89
imp 12133 121
spec 643 5 2138
spec 12134 229 12135
mp 11826 12136 2138
mp 12124 12129 12137
mp 12050 12138 2138
mp 963 12121 12139
mp 11489 2138 12140
intro 12141
* 6 449
s 12143
= 169 12144
imp 12145 89
all 12146
imp 12147 89
* 1 12144
+ 12149 17
= 127 12150
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12148 12155
imp 12156 89
subst 2763 5 229 2138 2785
= 127 1479
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 1477 12163
imp 12164 89
= 864 3256
imp 12166 89
all 12167
imp 12168 89
+ 3261 127
= 439 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12169 12175
imp 12176 89
* 1471 439
s 12178
= 2564 12179
imp 12180 89
all 12181
imp 12182 89
* 1 12179
+ 12184 229
= 1032 12185
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 12183 12190
imp 12191 89
= 7 12179
imp 12193 89
all 12194
imp 12195 89
+ 12184 5
= 1032 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12196 12202
imp 12203 89
imp 12204 2569
imp 12192 12205
= 169 1996
imp 12207 89
all 12208
imp 12209 89
+ 2001 17
= 1015 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 12210 12216
imp 12217 89
imp 2009 104
imp 12218 12219
all 12220
spec 9205 229 9226
spec 12221 112 12222
spec 12206 1 12223
mp 12177 12224 2138
mp 3269 12225 2138
subst 12165 112 1 12226 2138
intro 12227
* 6 439
s 12229
= 169 12230
imp 12231 89
all 12232
imp 12233 89
* 1 12230
+ 12235 17
= 1032 12236
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 12234 12241
imp 12242 89
= 1 256
refl 229
law 12245
subst 12244 229 5 12158 12246
subst 12243 5 229 12247 2138
mp 3269 12228 12248
subst 12157 229 5 12158 12249
mp 11489 2138 12250
intro 12251
mp 12050 12142 12252
intro 12253
dne 12254
intro 12255
intro 12256
gen 12257
gen 12258
mp 11830 12048 12259
intro 12260
intro 12261
mp 11844 2138 2138
intro 12263
intro 12264
mp 11846 2138 12265
intro 12266
dne 12267
mp 11844 12262 12268
intro 12269
mp 11840 2138 2138
intro 12271
intro 12272
mp 11846 2138 12273
intro 12274
dne 12275
mp 11840 12270 12276
intro 12277
mp 11847 12278 2138
mp 12047 2138 12279
intro 12280
gen 12281
mp 11849 12036 12282
intro 12283
dne 12284
mp 11833 2138 12285
intro 12286
gen 12287
mp 11805 11822 12288
intro 12289
dne 12290
mp 11803 2138 12291
intro 12292
gen 12293
mp 11713 11792 12294
intro 12295
dne 12296
intro 12297
= 25 168
imp 12299 89
all 12300
imp 12301 89
imp 186 108
imp 12302 12303
spec 124 193 11986
spec 12304 17 12305
spec 102 1 2138
mp 102 12306 12307
mp 317 12308 2138
mp 655 12298 12309
intro 12310
intro 12311
gen 12312
mp 11737 11791 12313
mp 11716 11724 12314
intro 12315
intro 12316
intro 12317
gen 12318
gen 12319
gen 12320
gen 12321
mp 945 11707 12322
intro 12323
+ 778 5
= 12325 229
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 245 12330
imp 12331 89
+ 778 17
= 12333 229
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 423 12338
imp 12339 89
* 10547 1
+ 12341 112
= 12342 256
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 10673 12347
imp 12348 89
+ 12341 5
= 12350 256
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
imp 10718 12355
imp 12356 89
imp 12357 2769
imp 12349 12358
* 275 1
+ 12360 17
= 12361 263
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 10611 12366
imp 12367 89
+ 12360 5
= 12369 263
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
imp 279 12374
imp 12375 89
imp 12376 104
imp 12368 12377
all 12378
= 888 449
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 887 12384
imp 12385 89
= 541 449
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 539 12391
imp 12392 89
imp 12393 104
imp 12386 12394
all 12395
all 12396
spec 907 127 2138
spec 12397 554 12398
spec 12379 5 12399
spec 12359 1 12400
imp 10726 12357
* 821 1
+ 12403 5
= 12404 263
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 825 12409
imp 12410 89
imp 834 12411
all 12412
= 449 570
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 559 12418
imp 12419 89
= 561 449
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 559 12425
imp 12426 89
imp 12420 12427
all 12428
all 12429
spec 912 127 2138
spec 12430 112 12431
spec 12413 17 12432
spec 12402 5 12433
mp 431 12434 2138
mp 12340 12401 12435
spec 12402 1 12433
mp 254 12437 2138
mp 12332 12436 12438
intro 12439
intro 12440
gen 12441
gen 12442
gen 12443
gen 12444
gen 12445
mp 920 12324 12446
intro 12447
mp 559 2138 2138
intro 12449
intro 12450
mp 576 2138 12451
intro 12452
dne 12453
mp 559 2138 12454
mp 574 2138 2138
intro 12456
intro 12457
mp 576 2138 12458
intro 12459
dne 12460
spec 12335 1 2138
* 241 5
+ 12463 17
= 12464 1
subst 7070 127 570 2138 7072
= 12464 42
= 778 246
spec 66 555 2138
spec 12468 1 12469
refl 561
law 12471
subst 12467 560 569 12470 12472
subst 12465 570 127 12466 12473
mp 562 12462 12474
intro 12475
mp 12337 2138 12476
intro 12477
gen 12478
mp 573 12461 12479
intro 12480
dne 12481
mp 565 12455 12482
intro 12483
intro 12484
gen 12485
gen 12486
gen 12487
gen 12488
mp 913 12448 12489
intro 12490
imp 874 89
all 12492
+ 869 17
= 870 12494
= 7218 1541
imp 12496 2623
= 7236 13
imp 12498 2664
all 12499
spec 46 112 2138
spec 12500 17 12501
spec 12497 869 12502
* 273 17
+ 12504 127
= 12505 1
* 273 1
+ 12507 112
+ 12504 112
= 12508 12509
imp 655 2769
imp 121 12511
spec 214 5 2138
spec 12512 1 12513
= 349 273
imp 12515 89
all 12516
imp 12517 89
= 864 1100
imp 12519 89
all 12520
imp 12521 89
+ 996 112
= 12523 256
+ 12507 127
= 12525 256
imp 12526 204
imp 12524 12527
imp 12522 12528
= 2564 1471
imp 12530 89
all 12531
imp 12532 89
+ 1369 127
= 12534 263
* 1100 1
+ 12536 229
= 12537 263
imp 12538 204
imp 12535 12539
imp 12533 12540
all 12541
= 2628 450
imp 12543 89
all 12544
imp 12545 89
+ 4042 229
= 12547 449
* 1471 1
+ 12549 17
= 12550 449
imp 12551 204
imp 12548 12552
imp 12546 12553
all 12554
all 12555
= 864 1277
imp 12557 89
all 12558
imp 12559 89
+ 4152 112
= 12561 432
* 450 1
+ 12563 17
= 12564 432
imp 12565 204
imp 12562 12566
imp 12560 12567
all 12568
all 12569
all 12570
= 870 439
= 873 439
imp 12573 204
imp 12572 12574
imp 868 12575
all 12576
all 12577
all 12578
all 12579
spec 882 229 2138
spec 12580 127 12581
spec 12571 17 12582
spec 12556 112 12583
spec 12542 1 12584
spec 12529 5 12585
mp 12518 12586 2138
mp 874 12587 2138
mp 871 12588 2138
mp 108 12514 12589
= 2564 1100
imp 12591 89
all 12592
imp 12593 89
= 12505 256
= 12508 256
imp 12596 655
imp 12595 12597
imp 12594 12598
= 2628 1471
imp 12600 89
all 12601
imp 12602 89
+ 1369 229
= 12604 263
+ 12536 127
= 12606 263
imp 12607 204
imp 12605 12608
imp 12603 12609
all 12610
= 7099 450
imp 12612 89
all 12613
imp 12614 89
+ 4042 256
= 12616 449
imp 12617 12552
imp 12615 12618
all 12619
all 12620
spec 12571 112 12582
spec 12621 17 12622
spec 12611 5 12623
spec 12599 1 12624
mp 868 12625 2138
mp 871 12626 2138
mp 874 12627 2138
mp 204 12590 12628
subst 2763 5 1 12629 2785
subst 4744 1 5 12630 4842
refl 12494
law 12632
subst 12510 5 1 12631 12633
= 1 12523
refl 873
law 12636
subst 12635 873 229 2138 12637
subst 7068 873 12494 12634 12638
subst 12506 229 12494 12639 2138
mp 12495 12503 12640
mp 2559 2138 12641
intro 12642
gen 12643
mp 12493 2138 12644
intro 12645
dne 12646
mp 37 2138 12647
intro 12648
gen 12649
mp 891 2138 12650
intro 12651
dne 12652
intro 12653
mp 899 2138 2138
intro 12655
intro 12656
mp 901 2138 12657
intro 12658
dne 12659
mp 899 12654 12660
intro 12661
mp 539 2138 2138
intro 12663
intro 12664
mp 901 2138 12665
intro 12666
dne 12667
mp 539 12662 12668
intro 12669
mp 902 12670 2138
intro 12671
mp 892 2138 2138
intro 12673
intro 12674
mp 894 2138 12675
intro 12676
dne 12677
mp 892 12672 12678
intro 12679
mp 887 2138 2138
intro 12681
intro 12682
mp 894 2138 12683
intro 12684
dne 12685
mp 887 12680 12686
intro 12687
mp 895 12688 2138
intro 12689
intro 12690
gen 12691
gen 12692
gen 12693
gen 12694
mp 908 12491 12695
intro 12696
s 12505
+ 12698 1
= 12699 12505
imp 12700 89
all 12701
imp 12702 89
spec 181 870 2138
+ 12523 1
= 12705 12505
imp 12706 89
all 12707
imp 12708 89
= 12699 12523
imp 12710 89
all 12711
imp 12712 89
+ 7542 229
s 12714
+ 12715 1
* 1100 17
+ 12717 127
= 12716 12718
imp 12719 89
all 12720
imp 12721 89
+ 12718 1
= 12723 5
imp 12724 89
all 12725
imp 12726 89
= 12716 5
imp 12728 89
all 12729
imp 12730 89
imp 12727 12731
imp 12722 12732
* 1471 127
+ 12734 256
s 12735
+ 12736 1
= 12737 17
imp 12738 89
all 12739
imp 12740 89
= 12737 5
imp 12742 89
all 12743
imp 12744 89
imp 108 12745
imp 12741 12746
all 12747
s 870
spec 125 12749 2138
spec 12748 873 12750
spec 12733 870 12751
+ 12504 273
+ 12753 1
= 12754 12523
imp 12755 89
all 12756
imp 12757 89
= 12699 12753
imp 12759 89
all 12760
imp 12761 89
+ 7542 1100
= 12716 12763
imp 12764 89
all 12765
imp 12766 89
+ 12763 1
= 12768 5
imp 12769 89
all 12770
imp 12771 89
imp 12772 12731
imp 12767 12773
+ 869 255
spec 12748 12775 12750
spec 12774 873 12776
+ 12504 255
+ 12778 1
= 12779 12753
imp 12780 89
all 12781
imp 12782 89
= 12699 12778
imp 12784 89
all 12785
imp 12786 89
+ 7542 273
= 12716 12788
imp 12789 89
all 12790
imp 12791 89
+ 12788 1
= 12793 5
imp 12794 89
all 12795
imp 12796 89
imp 12797 12731
imp 12792 12798
+ 869 239
spec 12748 12800 12750
spec 12799 12775 12801
= 12749 12800
= 12698 1
imp 12804 12731
spec 110 12749 2138
spec 12805 12800 12806
= 1 12778
addS 869 112
law 12809
refl 12800
law 12811
subst 12808 12800 12749 12810 12812
mp 12803 12807 12813
mp 12787 12802 12814
+ 12504 1
= 12816 12504
imp 12817 89
all 12818
imp 12819 89
+ 7542 1
= 12821 7542
imp 12822 89
all 12823
imp 12824 89
+ 7542 5
= 12793 12826
imp 12827 89
all 12828
imp 12829 89
imp 2568 12830
imp 12825 12831
+ 12734 1
= 12833 12734
imp 12834 89
all 12835
imp 12836 89
+ 12734 17
+ 12838 1
+ 12734 5
= 12839 12840
imp 12841 89
all 12842
imp 12843 89
imp 108 12844
imp 12837 12845
all 12846
* 450 229
+ 12848 1
= 12849 112
imp 12850 89
all 12851
imp 12852 89
+ 12848 17
+ 12854 1
= 12855 135
imp 12856 89
all 12857
imp 12858 89
imp 108 12859
imp 12853 12860
all 12861
all 12862
spec 144 869 2138
spec 12863 869 12864
spec 12847 239 12865
spec 12832 255 12866
spec 92 869 2138
mp 12820 12867 12868
mp 868 12869 2138
mp 12783 12815 12870
mp 12762 12777 12871
+ 996 1
= 12873 12523
imp 12874 89
all 12875
imp 12876 89
= 12754 996
imp 12878 89
all 12879
imp 12880 89
= 12768 12717
imp 12882 89
all 12883
imp 12884 89
+ 12717 1
= 12886 5
imp 12887 89
all 12888
imp 12889 89
imp 12890 12772
imp 12885 12891
+ 12734 1471
+ 12893 1
= 12894 17
imp 12895 89
all 12896
imp 12897 89
= 12894 5
imp 12899 89
all 12900
imp 12901 89
imp 108 12902
imp 12898 12903
all 12904
spec 125 12775 2138
spec 12905 872 12906
spec 12892 873 12907
* 273 168
+ 12909 1
= 12910 996
imp 12911 89
all 12912
imp 12913 89
= 12754 12909
imp 12915 89
all 12916
imp 12917 89
* 1100 239
= 12768 12919
imp 12920 89
all 12921
imp 12922 89
+ 12919 1
= 12924 5
imp 12925 89
all 12926
imp 12927 89
imp 12928 12772
imp 12923 12929
* 255 6
spec 12905 12931 12906
spec 12930 872 12932
= 12775 12931
= 12753 1
imp 12935 12772
spec 110 12775 2138
spec 12936 12931 12937
= 1 12909
mulS 255 5
law 12940
refl 12931
law 12942
subst 12939 12931 12775 12941 12943
mp 12934 12938 12944
mp 12918 12933 12945
= 2564 273
imp 12947 89
all 12948
imp 12949 89
= 2628 1100
imp 12951 89
all 12952
imp 12953 89
= 12924 1369
imp 12955 89
all 12956
imp 12957 89
imp 4727 12958
imp 12954 12959
= 7099 1471
imp 12961 89
all 12962
imp 12963 89
* 1471 17
+ 12965 1
= 12966 4042
imp 12967 89
all 12968
imp 12969 89
imp 108 12970
imp 12964 12971
all 12972
= 10903 112
imp 12974 89
all 12975
imp 12976 89
+ 11011 1
= 12978 148
imp 12979 89
all 12980
imp 12981 89
imp 108 12982
imp 12977 12983
all 12984
all 12985
spec 157 255 2138
spec 12986 255 12987
spec 12973 6 12988
spec 12960 1 12989
spec 92 255 2138
mp 12950 12990 12991
mp 186 12992 2138
mp 12914 12946 12993
mp 12881 12908 12994
= 873 873
spec 12875 17 2138
mp 12996 12997 12637
intro 12998
mp 12877 12995 12999
mp 12758 12872 13000
mp 12713 12752 13001
= 873 870
= 12523 1
imp 13004 12727
spec 110 873 2138
spec 13005 870 13006
= 1 12505
refl 870
law 13009
subst 13008 870 229 2138 13010
subst 13004 229 870 13011 2138
mp 13003 13007 13012
mp 12709 13002 13013
mp 12703 12704 13014
intro 13015
imp 204 89
spec 221 1 2138
spec 220 5 13018
mp 13017 13019 2138
mp 186 13016 13020
intro 13021
dne 13022
intro 13023
intro 13024
intro 13025
gen 13026
gen 13027
gen 13028
gen 13029
gen 13030
gen 13031
mp 883 12697 13032
intro 13033
+ 5 569
= 13035 127
spec 11981 569 2138
* 5 241
+ 17 13038
= 13039 1
= 25 42
spec 15 5 2138
spec 13041 569 13042
subst 13040 570 127 12466 13043
mp 13036 13037 13044
intro 13045
mp 11983 2138 13046
intro 13047
gen 13048
mp 573 12461 13049
intro 13050
dne 13051
intro 13052
gen 13053
gen 13054
gen 13055
gen 13056
mp 863 13034 13057
intro 13058
* 6 229
s 13060
* 13061 1
* 10547 17
s 13063
= 13062 13064
imp 13065 89
all 13066
imp 13067 89
imp 1994 13068
all 13069
imp 13070 89
all 13071
imp 204 704
imp 620 13073
all 13074
* 6 256
s 13076
* 13077 1
* 319 17
s 13079
= 13078 13080
imp 13081 89
all 13082
imp 13083 89
imp 317 13084
all 13085
imp 13086 89
all 13087
imp 13088 89
imp 13075 13089
imp 696 13090
spec 763 17 2138
spec 13091 5 13092
mp 801 13093 2138
mp 808 13094 2138
= 5 10674
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 10673 13100
imp 13101 89
imp 978 11489
imp 963 13103
all 13104
all 13105
imp 13106 89
imp 13102 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
s 12463
* 240 229
+ 13114 17
* 13113 13115
+ 229 13116
= 13117 424
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 423 13122
imp 13123 89
* 275 112
s 13125
* 274 263
+ 13127 127
* 13126 13128
+ 263 13129
= 13130 827
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
imp 825 13135
imp 13136 89
imp 834 13137
imp 819 13138
all 13139
all 13140
imp 13141 89
imp 13124 13142
imp 13143 89
s 560
* 554 127
+ 13146 5
* 13145 13147
+ 127 13148
spec 13110 13149 2138
= 25 240
imp 13151 89
all 13152
imp 13153 89
imp 121 12133
spec 175 5 2138
spec 13155 554 13156
= 128 240
imp 13158 89
all 13159
imp 13160 89
= 25 127
imp 13162 89
all 13163
imp 13164 89
imp 2749 121
imp 2705 13166
= 128 17
imp 13168 89
all 13169
imp 13170 89
imp 108 924
imp 13171 13172
all 13173
spec 125 5 2138
spec 13174 112 13175
spec 13167 554 13176
mp 13165 13177 2138
+ 10496 1
= 13179 240
imp 13180 89
all 13181
imp 13182 89
= 128 10496
imp 13184 89
all 13185
imp 13186 89
* 51 229
= 2741 13188
imp 13189 89
all 13190
imp 13191 89
+ 13188 1
= 13193 5
imp 13194 89
all 13195
imp 13196 89
imp 13197 2749
imp 13192 13198
all 9132
imp 13200 89
imp 108 5758
imp 13201 13202
all 13203
spec 125 112 2138
spec 13204 7817 13205
spec 13199 554 13206
= 112 7817
imp 2569 2749
spec 110 112 2138
spec 13209 7817 13210
= 1 10496
spec 56 112 2138
refl 7817
law 13214
subst 13212 7817 112 13213 13215
mp 13208 13211 13216
mp 13187 13207 13217
= 128 127
imp 13219 89
all 13220
imp 13221 89
= 530 239
imp 13223 89
all 13224
imp 13225 89
= 530 255
imp 13227 89
all 13228
imp 13229 89
= 13193 869
imp 13231 89
all 13232
imp 13233 89
imp 2749 13234
imp 13230 13235
= 530 273
imp 13237 89
all 13238
imp 13239 89
+ 8131 1
= 13241 996
imp 13242 89
all 13243
imp 13244 89
imp 108 13245
imp 13240 13246
all 13247
= 13241 148
imp 13249 89
all 13250
imp 13251 89
imp 108 13252
imp 801 13253
all 13254
all 13255
spec 157 51 2138
spec 13256 168 13257
spec 13248 112 13258
spec 13236 112 13259
spec 534 17 2138
mp 13226 13260 13261
spec 92 112 2138
mp 13222 13262 13263
mp 13183 13218 13264
mp 13161 13178 13265
mp 13154 13157 13266
mp 423 2138 13267
* 1 13147
+ 13269 127
* 13270 555
+ 13271 5
= 13149 13272
spec 13119 13270 2138
s 778
* 13275 13115
+ 229 13276
* 1 13115
+ 13278 229
* 13279 241
+ 13280 17
= 13277 13281
s 12341
* 10546 256
+ 13284 5
* 13283 13285
+ 256 13286
* 1 13285
+ 13288 256
* 13289 10547
+ 13290 5
= 13287 13291
all 13292
s 12360
* 274 17
+ 13295 5
* 13294 13296
+ 17 13297
* 1 13296
+ 13299 17
* 13300 275
+ 13301 5
= 13298 13302
all 13303
all 13304
spec 776 554 2138
spec 13305 127 13306
spec 13293 5 13307
spec 13282 1 13308
mp 13273 13274 13309
intro 13310
mp 13121 13268 13311
intro 13312
mp 13124 2138 13313
= 12403 13129
imp 13315 89
all 13316
imp 13317 89
* 1569 1
= 13319 5
imp 13320 89
all 13321
imp 13322 89
+ 449 5
= 13324 1575
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 1573 13329
imp 13330 89
imp 13323 13331
imp 1582 13332
+ 13284 112
* 13064 13334
* 2140 1
= 13336 5
imp 13337 89
all 13338
imp 13339 89
+ 432 5
= 13341 2146
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 2144 13346
imp 13347 89
imp 13340 13348
imp 2153 13349
all 13350
* 2376 1
= 13352 5
imp 13353 89
all 13354
imp 13355 89
+ 439 5
= 13357 3247
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 3246 13362
imp 13363 89
imp 13356 13364
imp 3254 13365
all 13366
all 13367
= 1032 424
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 423 13373
imp 13374 89
+ 1032 5
= 13376 424
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 423 13381
imp 13382 89
imp 782 13383
imp 13375 13384
all 13385
all 13386
all 13387
spec 796 256 2138
spec 13388 229 13389
spec 13368 5 13390
spec 13351 1 13391
spec 13333 13335 13392
mp 834 13393 2138
= 12403 13126
imp 13395 89
all 13396
imp 13397 89
* 1102 127
s 13399
= 13319 13400
imp 13401 89
all 13402
imp 13403 89
* 13400 5
= 13319 13405
imp 13406 89
all 13407
imp 13408 89
imp 13404 13409
= 13336 17
imp 13411 89
all 13412
imp 13413 89
= 13336 69
imp 13415 89
all 13416
imp 13417 89
imp 13414 13418
all 13419
spec 640 13061 2138
spec 13420 13064 13421
spec 13410 13334 13422
* 6 263
s 13424
* 13425 1
= 13426 13400
imp 13427 89
all 13428
imp 13429 89
imp 1014 13430
spec 13431 5 2138
mp 819 13432 2138
mp 13398 13423 13433
mp 13318 13394 13434
intro 13435
intro 13436
gen 13437
gen 13438
mp 13141 13314 13439
intro 13440
mp 13144 13150 13441
intro 13442
mp 13112 2138 13443
intro 13444
gen 13445
mp 13072 13095 13446
intro 13447
dne 13448
intro 13449
intro 13450
intro 13451
gen 13452
gen 13453
gen 13454
gen 13455
mp 858 13059 13456
intro 13457
mp 423 2138 2138
intro 13459
intro 13460
mp 430 2138 13461
intro 13462
dne 13463
mp 423 2138 13464
mp 428 2138 2138
intro 13466
intro 13467
mp 430 2138 13468
intro 13469
dne 13470
+ 256 17
= 13472 10674
imp 13473 89
all 13474
imp 13475 89
= 12341 17
imp 13477 89
all 13478
+ 263 112
+ 280 127
= 13480 13481
imp 13482 89
all 13483
imp 13484 89
* 8 10547
+ 13486 112
= 13472 13487
spec 13483 8 2138
* 18 275
+ 13490 127
= 1541 13491
* 5 10547
+ 13493 112
refl 256
law 13495
subst 10520 256 13494 2138 13496
* 17 275
+ 13498 127
+ 13499 1
= 13500 13491
* 275 5
= 1 13502
refl 12341
law 13504
subst 13503 12341 17 2138 13505
subst 5707 17 12341 13506 5709
+ 13499 13502
= 13508 1
* 127 229
* 1 13510
* 1 229
* 5 13510
* 5 229
+ 13514 112
+ 13513 13515
+ 5 13516
+ 13512 13517
+ 13511 13518
+ 1 13519
= 1 13491
= 13491 1
+ 13513 13514
+ 5 13523
+ 13512 13524
+ 13511 13525
+ 1 13526
+ 13527 112
* 229 256
* 5 13529
* 5 256
* 17 13529
* 17 256
+ 13532 13533
+ 17 13534
+ 13531 13535
+ 13530 13536
+ 5 13537
+ 13538 127
= 13539 1
+ 13526 112
+ 1 13541
+ 13537 127
+ 5 13543
= 13544 8
= 13543 1
+ 13525 112
+ 13511 13547
+ 13536 127
+ 13530 13549
+ 13530 1
= 13550 13551
= 13549 1
+ 13524 112
+ 13512 13554
+ 13535 127
+ 13531 13556
+ 13531 1
= 13557 13558
= 13556 1
+ 13523 112
+ 5 13561
+ 13534 127
+ 17 13563
= 13564 25
+ 13534 1
+ 13533 1
+ 13532 13567
= 13566 13568
* 256 263
* 112 13570
+ 13571 5
+ 13572 1
+ 13571 8
= 13573 13574
all 13575
spec 23 13513 2138
spec 13576 13514 13577
spec 13569 112 13578
refl 13562
law 13580
subst 13565 13561 13516 13579 13581
+ 13535 1
+ 17 13566
= 13583 13584
+ 112 8
= 159 13586
all 13587
spec 23 5 2138
spec 13588 13523 13589
spec 13585 112 13590
subst 13560 13562 13517 13582 13591
refl 13555
law 13593
subst 13559 13554 13517 13592 13594
+ 13536 1
+ 13531 13583
= 13596 13597
* 17 263
+ 13599 5
+ 13600 1
+ 13599 8
= 13601 13602
all 13603
spec 23 13512 2138
spec 13604 13524 13605
spec 13598 112 13606
subst 13553 13555 13518 13595 13607
refl 13548
law 13609
subst 13552 13547 13518 13608 13610
+ 13537 1
+ 13530 13596
= 13612 13613
* 17 13570
+ 13615 5
+ 13616 1
+ 13615 8
= 13617 13618
all 13619
spec 23 13511 2138
spec 13620 13525 13621
spec 13614 112 13622
subst 13546 13548 13519 13611 13623
refl 13542
law 13625
subst 13545 13541 13519 13624 13626
+ 13538 1
+ 5 13612
= 13628 13629
spec 23 1 2138
spec 22 13526 13631
spec 13630 112 13632
subst 13540 13542 13520 13627 13633
= 13491 7218
= 13490 1
+ 13510 229
+ 51 13637
* 13 13638
+ 13529 256
+ 51 13640
* 466 13641
= 13642 1
+ 13511 13512
+ 1 13644
+ 13645 13524
+ 13530 13531
+ 5 13647
+ 13648 13535
= 13649 1
+ 13644 13524
+ 1 13651
+ 13647 13535
+ 5 13653
= 13654 8
+ 13647 1
+ 13530 13558
= 13656 13657
spec 13620 13512 13621
spec 13658 13524 13659
refl 13652
law 13661
subst 13655 13651 13526 13660 13662
+ 13648 1
+ 5 13656
= 13664 13665
spec 22 13644 13631
spec 13666 13524 13667
subst 13650 13652 13527 13663 13668
* 1 13638
* 5 13638
+ 13670 13671
* 5 13641
* 17 13641
+ 13673 13674
= 13675 1
+ 13645 13671
+ 13648 13674
= 13678 13664
= 13674 1
* 5 51
* 5 13637
+ 13681 13682
* 17 51
* 17 13640
+ 13684 13685
= 13686 1
+ 5 13682
+ 17 13685
= 13689 25
+ 13529 1
* 17 13691
+ 13532 70
= 13692 13693
* 112 8
+ 148 629
= 13695 13696
all 13697
spec 74 5 2138
spec 13698 13510 13699
spec 13694 229 13700
refl 13688
law 13702
subst 13690 13682 13523 13701 13703
+ 1 13685
= 13686 13705
spec 53 5 2138
refl 13683
law 13708
subst 13706 13681 5 13707 13709
subst 13687 13688 13524 13704 13710
* 17 530
+ 13684 70
= 13712 13713
spec 13698 51 13699
spec 13714 13637 13715
subst 13680 13683 13524 13711 13716
refl 13677
law 13718
subst 13679 13671 13524 13717 13719
+ 1 13674
= 13675 13721
= 13673 1
* 1 13637
+ 52 13724
* 5 13640
+ 13681 13726
= 13727 1
+ 1 13724
+ 5 13726
= 13730 8
* 5 13691
+ 13530 59
= 13732 13733
spec 74 1 2138
spec 73 13510 13735
spec 13734 229 13736
refl 13729
law 13738
subst 13731 13724 13644 13737 13739
+ 1 13726
= 13727 13741
spec 53 1 2138
refl 13725
law 13744
subst 13742 52 1 13743 13745
subst 13728 13729 13645 13740 13746
* 5 530
+ 13681 59
= 13748 13749
spec 73 51 13735
spec 13750 13637 13751
subst 13723 13725 13645 13747 13752
refl 13672
law 13754
subst 13722 13670 13645 13753 13755
subst 13676 13677 13646 13720 13756
* 466 1
+ 59 70
= 13758 13759
spec 80 1 2138
spec 79 5 13761
spec 13760 13638 13762
subst 13643 13672 13646 13757 13763
subst 13643 13646 13527 13669 13764
* 13 10547
* 466 275
= 13767 13758
= 275 1
+ 13637 51
+ 13640 51
= 13771 1
+ 51 229
+ 13510 13773
+ 13529 530
+ 51 13691
= 13775 13776
+ 13570 8
+ 13570 1
+ 5 13779
= 13778 13780
all 13781
spec 34 13510 2138
spec 13782 51 13783
spec 13777 229 13784
+ 229 51
+ 13510 13786
+ 256 51
+ 13529 13788
= 13789 13691
+ 1 256
= 5754 13791
spec 15 229 2138
spec 13792 51 13793
refl 13787
law 13795
subst 13790 13786 13773 13794 13796
+ 13640 1
+ 13529 5754
= 13798 13799
+ 13570 5
+ 13801 1
= 13802 13778
all 13803
spec 23 13510 2138
spec 13804 229 13805
spec 13800 51 13806
subst 13772 13787 13774 13797 13807
subst 13772 13774 13638 13785 13808
s 13637
= 1 13771
+ 13637 0
s 13812
+ 13640 0
s 13814
= 13815 193
add0 13637
law 13817
refl 13813
law 13819
subst 13816 13812 13637 13818 13820
addS 13637 0
law 13822
subst 13772 13813 13810 13821 13823
refl 13770
law 13825
subst 13811 13770 13810 13824 13826
= 275 193
= 274 1
+ 51 127
* 13830 229
* 13773 256
= 13832 1
+ 229 13510
spec 13792 13510 13793
+ 13188 13510
* 51 256
+ 13837 13529
+ 1 13529
= 13838 13839
spec 56 229 2138
refl 13836
law 13842
subst 13840 13188 229 13841 13843
* 13773 1
* 229 1
+ 55 13846
= 13845 13847
+ 51 5
* 13849 1
+ 55 59
= 13850 13851
all 13852
spec 80 51 2138
spec 13853 127 13854
spec 13848 229 13855
subst 13833 13836 13834 13844 13856
subst 13833 13834 13637 13835 13857
* 1 256
= 274 13859
= 273 1
+ 127 51
= 2741 7236
spec 15 127 2138
spec 13863 51 13864
= 1 13786
= 13786 1
+ 127 0
s 13868
+ 229 0
s 13870
= 13871 193
add0 127
law 13873
refl 13869
law 13875
subst 13872 13868 127 13874 13876
addS 127 0
law 13878
subst 13867 13869 255 13877 13879
refl 13862
law 13881
subst 13866 13862 255 13880 13882
subst 13861 13862 13830 13865 13883
refl 10546
law 13885
subst 13860 255 13830 13884 13886
subst 13829 13831 13637 13858 13887
refl 10547
law 13889
subst 13828 10546 13637 13888 13890
subst 13769 13810 13770 13827 13891
subst 13769 13770 13638 13809 13892
refl 13766
law 13894
subst 13768 10547 13638 13893 13895
= 13490 280
spec 13041 1 13042
refl 13486
law 13899
subst 13897 8 13 13898 13900
subst 13636 13766 13639 13896 13901
subst 13636 13639 13527 13765 13902
refl 13487
law 13904
subst 13635 13486 13527 13903 13905
subst 13522 13528 13520 13634 13906
subst 13521 13487 13520 13907 13905
+ 13517 13645
+ 13533 127
+ 13532 13910
+ 17 13911
+ 13912 13648
= 13913 1
+ 13512 13516
+ 13511 13915
+ 1 13916
+ 5 13917
+ 13531 13911
+ 13530 13919
+ 5 13920
+ 17 13921
= 13922 1
+ 5 13916
+ 1 13924
+ 17 13920
+ 5 13926
= 13927 8
= 13926 1
+ 5 13915
+ 13511 13930
+ 17 13919
+ 13530 13932
= 13933 13551
+ 17 13558
+ 13531 25
= 13935 13936
+ 5 113
= 13586 13938
all 13939
spec 34 5 2138
spec 13940 13512 13941
spec 13937 13516 13942
refl 13931
law 13944
subst 13934 13930 13518 13943 13945
+ 17 13551
+ 13530 25
= 13947 13948
spec 13940 13511 13941
spec 13949 13915 13950
subst 13929 13931 13519 13946 13951
refl 13925
law 13953
subst 13928 13924 13519 13952 13954
spec 13940 1 13941
spec 32 13916 13956
subst 13923 13925 13520 13955 13957
+ 13516 13645
+ 5 13959
+ 13911 13648
+ 17 13961
= 13962 25
= 13961 1
+ 13512 13515
+ 13511 13965
+ 1 13966
+ 13513 13967
+ 13531 13910
+ 13530 13969
+ 5 13970
+ 13532 13971
= 13972 1
+ 13513 13966
+ 1 13974
+ 13532 13970
+ 5 13976
= 13977 8
= 13976 1
+ 13513 13965
+ 13511 13980
+ 13532 13969
+ 13530 13982
= 13983 13551
+ 13532 13558
+ 13532 1
+ 13531 13986
= 13985 13987
+ 13571 1
+ 5 13989
= 13574 13990
all 13991
spec 34 13513 2138
spec 13992 13512 13993
spec 13988 13515 13994
refl 13981
law 13996
subst 13984 13980 13915 13995 13997
+ 13532 13551
+ 13530 13986
= 13999 14000
spec 13992 13511 13993
spec 14001 13965 14002
subst 13979 13981 13916 13998 14003
refl 13975
law 14005
subst 13978 13974 13916 14004 14006
+ 13532 8
+ 5 13986
= 14008 14009
spec 13992 1 13993
spec 14010 13966 14011
subst 13973 13975 13917 14007 14012
+ 13515 13645
+ 13513 14014
+ 13910 13648
+ 13532 14016
= 14017 13986
= 14016 1
+ 13512 112
+ 13511 14020
+ 1 14021
+ 13514 14022
+ 13531 127
+ 13530 14024
+ 5 14025
+ 13533 14026
= 14027 1
+ 13514 14021
+ 1 14029
+ 13533 14025
+ 5 14031
= 14032 8
= 14031 1
+ 13514 14020
+ 13511 14035
+ 13533 14024
+ 13530 14037
= 14038 13551
+ 13533 13558
+ 13531 13567
= 14040 14041
* 112 263
+ 14043 8
+ 14043 1
+ 5 14045
= 14044 14046
all 14047
spec 34 13514 2138
spec 14048 13512 14049
spec 14042 112 14050
refl 14036
law 14052
subst 14039 14035 13965 14051 14053
+ 13533 13551
+ 13530 13567
= 14055 14056
spec 14048 13511 14049
spec 14057 14020 14058
subst 14034 14036 13966 14054 14059
refl 14030
law 14061
subst 14033 14029 13966 14060 14062
+ 13533 8
+ 5 13567
= 14064 14065
spec 14048 1 14049
spec 14066 14021 14067
subst 14028 14030 13967 14063 14068
+ 112 13645
+ 13514 14070
+ 127 13648
+ 13533 14072
= 14073 13567
= 14072 1
+ 112 13644
+ 1 14076
+ 127 13647
+ 5 14078
= 14079 8
= 14078 1
+ 112 13512
+ 13511 14082
+ 127 13531
+ 13530 14084
= 14085 13551
= 128 7218
spec 15 112 2138
spec 14087 13512 14088
refl 14083
law 14090
subst 14086 14082 14020 14089 14091
+ 127 13551
+ 13530 128
= 14093 14094
+ 229 8
+ 5 2741
= 14096 14097
all 14098
spec 34 112 2138
spec 14099 13511 14100
spec 14095 13512 14101
subst 14081 14083 14021 14092 14102
refl 14077
law 14104
subst 14080 14076 14021 14103 14105
+ 127 8
+ 5 128
= 14107 14108
spec 14099 1 14100
spec 14109 13644 14110
subst 14075 14077 14022 14106 14111
refl 14071
law 14113
subst 14074 14070 14022 14112 14114
+ 13910 1
+ 13533 128
= 14116 14117
+ 14043 5
+ 14119 1
= 14120 14044
all 14121
spec 23 13514 2138
spec 14122 112 14123
spec 14118 13645 14124
subst 14019 14071 14023 14115 14125
subst 14019 14023 13967 14069 14126
refl 14015
law 14128
subst 14018 14014 13967 14127 14129
+ 13911 1
+ 13532 14116
= 14131 14132
spec 13576 13515 13577
spec 14133 13645 14134
subst 13964 14015 13968 14130 14135
subst 13964 13968 13917 14013 14136
refl 13960
law 14138
subst 13963 13959 13917 14137 14139
+ 13912 1
+ 17 14131
= 14141 14142
spec 13588 13516 13589
spec 14143 13645 14144
subst 13914 13960 13918 14140 14145
subst 13914 13918 13520 13958 14146
+ 13517 12341
+ 13912 13502
= 14149 14141
= 13502 1
* 13638 1
* 13641 5
= 14153 1
* 13637 1
+ 55 14155
* 13640 5
+ 401 14157
= 14158 1
+ 1 14155
+ 5 14157
= 14161 8
= 14157 1
* 13510 1
+ 14164 13846
* 13529 5
* 256 5
+ 14166 14167
= 14168 1
+ 13511 13846
+ 13530 14167
= 14171 13551
* 256 1
= 14173 13859
spec 66 229 2138
spec 14174 1 14175
refl 14170
law 14177
subst 14172 13846 13512 14176 14178
+ 1 14167
= 14168 14180
= 14166 1
* 127 13512
* 229 13531
= 14184 1
* 1 127
* 14186 229
* 13514 1
* 5 13846
= 14188 14189
spec 86 1 2138
spec 85 127 14191
spec 14190 229 14192
* 127 1
* 14194 229
* 229 5
* 14196 256
= 14197 13859
= 13846 13512
spec 66 127 2138
spec 14199 1 14200
refl 14195
law 14202
subst 14198 14194 14186 14201 14203
= 1 14197
* 14196 1
* 229 59
= 14206 14207
* 14167 1
* 256 59
= 14209 14210
all 14211
spec 86 127 2138
spec 14212 1 14213
spec 14208 229 14214
subst 14205 14195 14183 14215 14203
subst 14185 14195 14187 14204 14216
subst 14185 14187 13511 14193 14217
* 127 13846
* 229 14167
= 14220 13846
refl 14219
law 14222
subst 14221 13846 13512 14176 14223
* 13529 1
* 229 14173
= 14225 14226
spec 14212 229 14213
spec 14227 1 14228
subst 14182 14219 14183 14224 14229
subst 14182 14183 13511 14218 14230
refl 14165
law 14232
subst 14181 14164 13511 14231 14233
subst 14169 14170 13644 14179 14234
* 13640 1
+ 14225 14173
= 14236 14237
* 13801 1
* 13570 1
+ 14240 59
= 14239 14241
all 14242
spec 80 13510 2138
spec 14243 229 14244
spec 14238 1 14245
subst 14163 14165 13644 14235 14246
refl 14160
law 14248
subst 14162 14155 13644 14247 14249
+ 1 14157
= 14158 14251
spec 56 1 2138
refl 14156
law 14254
subst 14252 55 1 14253 14255
subst 14159 14160 13645 14250 14256
* 13641 1
+ 55 14236
= 14258 14259
spec 13853 13637 13854
spec 14260 1 14261
subst 14154 14156 13645 14257 14262
= 13502 64
subst 14264 10547 13638 13893 13505
subst 14151 14152 13645 14263 14265
refl 14148
law 14267
subst 14150 12341 13645 14266 14268
+ 1 13502
= 13508 14270
= 13499 1
= 13499 7218
= 13498 1
= 13498 70
refl 13493
law 14276
subst 14275 10547 13638 13893 14277
subst 14274 13671 13524 13717 14278
refl 13494
law 14280
subst 14273 13493 13524 14279 14281
subst 14272 13554 13517 13592 14282
+ 13494 12341
refl 14284
law 14285
subst 14271 13494 13517 14283 14286
subst 13509 14148 13909 14269 14287
subst 13509 13909 13520 14147 14288
subst 13509 13520 13487 13908 14289
subst 13501 12341 17 13507 14290
subst 13492 13494 256 13497 14291
mp 13488 13489 14292
intro 14293
mp 13485 2138 14294
intro 14295
gen 14296
mp 13479 2138 14297
intro 14298
dne 14299
mp 13476 2138 14300
intro 14301
gen 14302
mp 427 13471 14303
intro 14304
dne 14305
mp 787 13465 14306
intro 14307
intro 14308
intro 14309
gen 14310
gen 14311
gen 14312
gen 14313
gen 14314
mp 797 13458 14315
intro 14316
+ 1127 17
* 946 14318
+ 112 14319
= 14320 1
* 5 112
* 1 14322
* 17 112
* 1 14324
* 112 112
* 17 14326
* 1 14327
+ 17 14324
+ 5 14329
+ 14328 14330
+ 14325 14331
+ 14323 14332
+ 64 14333
* 5 14318
+ 14335 112
* 14336 255
+ 14337 17
= 1 14338
= 14338 1
+ 14328 14329
+ 14325 14341
+ 14323 14342
+ 64 14343
+ 14344 5
* 5 17
* 17 127
* 5 14347
* 112 127
* 5 14349
* 127 127
* 112 14351
* 5 14352
+ 112 14349
+ 14353 14354
+ 14350 14355
+ 14348 14356
+ 14346 14357
+ 14358 17
= 14359 1
+ 14343 5
+ 64 14361
+ 14357 17
+ 14346 14363
+ 14346 1
= 14364 14365
= 14363 1
+ 14342 5
+ 14323 14368
+ 14356 17
+ 14348 14370
+ 14348 1
= 14371 14372
= 14370 1
+ 14341 5
+ 14325 14375
+ 14355 17
+ 14350 14377
+ 14350 1
= 14378 14379
= 14377 1
+ 14329 5
+ 14328 14382
+ 14354 17
+ 14353 14384
+ 14353 1
= 14385 14386
= 14384 1
+ 5 14324
+ 17 14389
+ 112 25
+ 17 113
= 14391 14392
all 14109
spec 34 17 2138
spec 14394 5 14395
spec 14393 14324 14396
+ 14324 5
+ 17 14398
+ 14349 17
+ 112 14400
= 14401 113
+ 14349 1
+ 1 14349
= 14403 14404
spec 15 14324 2138
spec 14405 5 14406
refl 14399
law 14408
subst 14402 14398 14389 14407 14409
+ 14354 1
+ 112 14403
= 14411 14412
+ 9116 1
= 14414 14107
all 14415
spec 23 17 2138
spec 14416 14324 14417
spec 14413 5 14418
subst 14388 14399 14390 14410 14419
subst 14388 14390 14330 14397 14420
refl 14383
law 14422
subst 14387 14382 14330 14421 14423
+ 14355 1
+ 14353 14411
= 14425 14426
* 229 229
* 127 14428
* 17 14429
+ 14430 5
+ 14431 1
+ 14430 8
= 14432 14433
all 14434
spec 23 14328 2138
spec 14435 14329 14436
spec 14427 5 14437
subst 14381 14383 14331 14424 14438
refl 14376
law 14440
subst 14380 14375 14331 14439 14441
+ 14356 1
+ 14350 14425
= 14443 14444
* 17 13510
+ 14446 5
+ 14447 1
+ 14446 8
= 14448 14449
all 14450
spec 23 14325 2138
spec 14451 14341 14452
spec 14445 5 14453
subst 14374 14376 14332 14442 14454
refl 14369
law 14456
subst 14373 14368 14332 14455 14457
+ 14357 1
+ 14348 14443
= 14459 14460
* 112 229
* 17 14462
+ 14463 5
+ 14464 1
+ 14463 8
= 14465 14466
all 14467
spec 23 14323 2138
spec 14468 14342 14469
spec 14461 5 14470
subst 14367 14369 14333 14458 14471
refl 14362
law 14473
subst 14366 14361 14333 14472 14474
+ 14358 1
+ 14346 14459
= 14476 14477
+ 14398 1
+ 14324 8
= 14479 14480
all 14481
spec 23 64 2138
spec 14482 14343 14483
spec 14478 5 14484
subst 14360 14362 14334 14475 14485
= 14338 42
= 14337 1
+ 14325 17
+ 64 14489
+ 51 112
* 14490 14491
+ 14350 112
+ 14346 14493
* 14494 13830
= 14495 1
+ 64 14323
+ 14497 14342
+ 14346 14348
+ 14499 1
+ 14346 14372
= 14500 14501
spec 14482 14323 14483
spec 14502 14342 14503
* 64 14491
* 14489 14491
+ 14505 14506
* 14346 13830
* 14493 13830
+ 14508 14509
= 14510 1
+ 14497 14506
+ 14499 14509
= 14513 14500
= 14509 1
+ 14325 14328
+ 14516 14329
+ 14350 14353
+ 14518 1
+ 14350 14386
= 14519 14520
spec 14451 14328 14452
spec 14521 14329 14522
* 14325 14491
* 17 14491
+ 14524 14525
* 14350 13830
* 112 13830
+ 14527 14528
= 14529 1
+ 14516 14525
+ 14518 14528
= 14532 14519
= 14528 1
+ 13684 14324
* 112 51
+ 14536 14349
= 14537 14404
spec 53 17 2138
refl 14535
law 14540
subst 14538 13684 17 14539 14541
* 112 530
+ 14536 629
= 14543 14544
* 127 8
* 127 5
+ 14547 14194
= 14546 14548
all 14549
spec 74 17 2138
spec 14550 51 14551
spec 14545 112 14552
subst 14534 14535 14329 14542 14553
refl 14531
law 14555
subst 14533 14525 14329 14554 14556
+ 1 14528
= 14529 14558
= 14527 1
* 14325 51
* 14325 112
+ 14561 14562
* 14350 51
* 14350 127
+ 14564 14565
= 14566 1
+ 14325 14562
+ 14350 14565
= 14569 14379
= 14565 1
* 14324 112
* 1 14572
* 14349 127
* 5 14574
= 14575 59
* 14349 1
* 112 14194
= 14577 14578
* 14547 1
* 127 59
= 14580 14581
all 14582
spec 86 17 2138
spec 14583 112 14584
spec 14579 112 14585
refl 14573
law 14587
subst 14576 14572 14327 14586 14588
* 14350 1
* 5 14577
= 14590 14591
spec 85 14324 14191
spec 14592 112 14593
subst 14571 14573 14328 14589 14594
refl 14568
law 14596
subst 14570 14562 14328 14595 14597
+ 1 14565
= 14566 14599
spec 53 14325 2138
refl 14563
law 14602
subst 14600 14561 14325 14601 14603
subst 14567 14568 14516 14598 14604
* 14350 530
+ 14564 14590
= 14606 14607
* 14446 8
* 14446 5
* 14446 1
+ 14610 14611
= 14609 14612
all 14613
spec 74 14325 2138
spec 14614 51 14615
spec 14608 112 14616
subst 14560 14563 14516 14605 14617
refl 14526
law 14619
subst 14559 14524 14516 14618 14620
subst 14530 14531 14517 14557 14621
* 14493 1
+ 14590 629
= 14623 14624
* 14447 1
+ 14611 59
= 14626 14627
all 14628
spec 80 14325 2138
spec 14629 17 14630
spec 14625 14491 14631
subst 14515 14526 14517 14622 14632
subst 14515 14517 14342 14523 14633
refl 14512
law 14635
subst 14514 14506 14342 14634 14636
+ 1 14509
= 14510 14638
= 14508 1
* 64 51
* 64 112
+ 14641 14642
* 14346 51
* 14346 127
+ 14644 14645
= 14646 1
+ 64 14642
+ 14346 14645
= 14649 14365
* 14346 1
* 5 70
= 14651 14652
spec 85 5 14191
spec 14653 112 14654
refl 14648
law 14656
subst 14650 14642 14323 14655 14657
+ 1 14645
= 14646 14659
spec 53 64 2138
refl 14643
law 14662
subst 14660 14641 64 14661 14663
subst 14647 14648 14497 14658 14664
* 14346 530
+ 14644 14651
= 14666 14667
* 14324 8
* 14324 5
* 14324 1
+ 14670 14671
= 14669 14672
all 14673
spec 74 64 2138
spec 14674 51 14675
spec 14668 112 14676
subst 14640 14643 14497 14665 14677
refl 14507
law 14679
subst 14639 14505 14497 14678 14680
subst 14511 14512 14498 14637 14681
* 14494 1
+ 14651 14623
= 14683 14684
* 14398 1
+ 14671 59
= 14686 14687
all 14688
spec 80 64 2138
spec 14689 14489 14690
spec 14685 14491 14691
subst 14496 14507 14498 14682 14692
subst 14496 14498 14344 14504 14693
* 14490 239
* 14494 255
= 14696 14683
= 255 1
+ 112 51
spec 14087 51 14088
= 1 13862
= 13862 1
+ 112 0
s 14703
= 13869 193
add0 112
law 14706
refl 14704
law 14708
subst 14705 14703 112 14707 14709
addS 112 0
law 14711
subst 14702 14704 239 14710 14712
refl 14699
law 14714
subst 14701 14699 239 14713 14715
subst 14698 14699 14491 14700 14716
refl 14695
law 14718
subst 14697 239 14491 14717 14719
* 1 255
= 14337 14721
= 14336 1
+ 64 14325
+ 14724 17
+ 14346 14350
+ 14726 1
+ 14346 14379
= 14727 14728
spec 14482 14325 14483
spec 14729 17 14730
= 14336 1541
= 14335 1
* 1 14389
* 5 25
+ 14346 59
= 14735 14736
spec 73 5 13735
spec 14737 14324 14738
= 14335 59
= 14318 1
= 14318 42
= 14194 14186
spec 66 112 2138
spec 14743 17 14744
refl 766
law 14746
subst 14742 685 14324 14745 14747
subst 14741 14398 14389 14407 14748
refl 769
law 14750
subst 14740 766 14389 14749 14751
subst 14733 14734 14724 14739 14752
refl 770
law 14754
subst 14732 769 14724 14753 14755
subst 14723 14725 14490 14731 14756
refl 771
law 14758
subst 14722 770 14490 14757 14759
subst 14488 14695 14492 14720 14760
subst 14488 14492 14344 14694 14761
refl 772
law 14763
subst 14487 771 14344 14762 14764
subst 14340 14345 14334 14486 14765
subst 14339 772 14334 14766 14764
+ 14328 14389
+ 14325 14768
+ 14323 14769
+ 64 14770
+ 17 14771
+ 17 14349
+ 14353 14773
+ 14350 14774
+ 14348 14775
+ 14346 14776
+ 112 14777
= 14778 1
+ 17 14770
+ 64 14780
+ 112 14776
+ 14346 14782
= 14783 14365
= 14782 1
+ 17 14769
+ 14323 14786
+ 112 14775
+ 14348 14788
= 14789 14372
= 14788 1
+ 17 14768
+ 14325 14792
+ 112 14774
+ 14350 14794
= 14795 14379
= 14794 1
+ 14328 14390
+ 112 14773
+ 14353 14799
= 14800 14386
refl 14798
law 14802
subst 14801 14390 14330 14397 14803
+ 112 14386
+ 14353 113
= 14805 14806
spec 14394 14328 14395
spec 14807 14389 14808
subst 14797 14798 14331 14804 14809
refl 14793
law 14811
subst 14796 14792 14331 14810 14812
+ 112 14379
+ 14350 113
= 14814 14815
spec 14394 14325 14395
spec 14816 14768 14817
subst 14791 14793 14332 14813 14818
refl 14787
law 14820
subst 14790 14786 14332 14819 14821
+ 112 14372
+ 14348 113
= 14823 14824
spec 14394 14323 14395
spec 14825 14769 14826
subst 14785 14787 14333 14822 14827
refl 14781
law 14829
subst 14784 14780 14333 14828 14830
+ 112 14365
+ 14346 113
= 14832 14833
spec 14394 64 14395
spec 14834 14770 14835
subst 14779 14781 14334 14831 14836
= 14320 113
= 14319 1
+ 1 7074
+ 51 14840
* 14841 14389
* 5 127
+ 5 14843
+ 51 14844
* 14845 14773
= 14846 1
+ 14323 14516
+ 64 14848
+ 14389 14849
+ 14348 14518
+ 14346 14851
+ 14773 14852
= 14853 1
+ 14328 14324
+ 14325 14855
+ 14323 14856
+ 64 14857
+ 5 14858
+ 14353 14349
+ 14350 14860
+ 14348 14861
+ 14346 14862
+ 17 14863
= 14864 1
+ 5 14857
+ 64 14866
+ 17 14862
+ 14346 14868
= 14869 14365
= 14868 1
+ 5 14856
+ 14323 14872
+ 17 14861
+ 14348 14874
= 14875 14372
= 14874 1
+ 5 14855
+ 14325 14878
+ 17 14860
+ 14350 14880
= 14881 14379
+ 17 14386
+ 14353 25
= 14883 14884
spec 13940 14328 13941
spec 14885 14324 14886
refl 14879
law 14888
subst 14882 14878 14768 14887 14889
+ 17 14379
+ 14350 25
= 14891 14892
spec 13940 14325 13941
spec 14893 14855 14894
subst 14877 14879 14769 14890 14895
refl 14873
law 14897
subst 14876 14872 14769 14896 14898
+ 17 14372
+ 14348 25
= 14900 14901
spec 13940 14323 13941
spec 14902 14856 14903
subst 14871 14873 14770 14899 14904
refl 14867
law 14906
subst 14870 14866 14770 14905 14907
+ 17 14365
+ 14346 25
= 14909 14910
spec 13940 64 13941
spec 14911 14857 14912
subst 14865 14867 14771 14908 14913
+ 14324 14849
+ 5 14915
+ 14349 14852
+ 17 14917
= 14918 25
= 14917 1
+ 14324 14848
+ 64 14921
+ 14349 14851
+ 14346 14923
= 14924 14365
= 14923 1
+ 14324 14516
+ 14323 14927
+ 14349 14518
+ 14348 14929
= 14930 14372
= 14929 1
+ 14324 14328
+ 14325 14933
+ 14349 14353
+ 14350 14935
= 14936 14379
spec 14405 14328 14406
refl 14934
law 14939
subst 14937 14933 14855 14938 14940
+ 14349 14379
+ 14350 14403
= 14942 14943
+ 13510 8
+ 13510 1
+ 5 14946
= 14945 14947
all 14948
spec 34 14324 2138
spec 14949 14325 14950
spec 14944 14328 14951
subst 14932 14934 14856 14941 14952
refl 14928
law 14954
subst 14931 14927 14856 14953 14955
+ 14349 14372
+ 14348 14403
= 14957 14958
spec 14949 14323 14950
spec 14959 14516 14960
subst 14926 14928 14857 14956 14961
refl 14922
law 14963
subst 14925 14921 14857 14962 14964
+ 14349 14365
+ 14346 14403
= 14966 14967
spec 14949 64 14950
spec 14968 14848 14969
subst 14920 14922 14858 14965 14970
refl 14916
law 14972
subst 14919 14915 14858 14971 14973
+ 14773 1
+ 17 14403
= 14975 14976
spec 13588 14324 13589
spec 14977 14849 14978
subst 14854 14916 14859 14974 14979
subst 14854 14859 14771 14914 14980
* 51 14389
* 14840 14389
+ 14982 14983
* 51 14773
* 14844 14773
+ 14985 14986
= 14987 1
+ 14389 14983
+ 14773 14986
= 14990 14975
= 14986 1
+ 14323 14328
+ 14724 14993
+ 14348 14353
+ 14726 14995
= 14996 1
+ 14325 14993
+ 64 14998
+ 14350 14995
+ 14346 15000
= 15001 14365
+ 14350 14372
+ 14348 14379
= 15003 15004
+ 14446 1
+ 5 15006
= 14449 15007
all 15008
spec 34 14325 2138
spec 15009 14323 15010
spec 15005 14328 15011
refl 14999
law 15013
subst 15002 14998 14848 15012 15014
spec 14729 14993 14730
subst 14997 14999 14849 15015 15016
* 7074 14389
+ 14734 15018
* 5 14773
* 14843 14773
+ 15020 15021
= 15022 1
+ 14724 15018
+ 14726 15021
= 15025 14727
= 15021 1
* 7074 5
* 7074 14324
+ 15028 15029
* 14843 17
* 14843 14349
+ 15031 15032
= 15033 1
+ 14323 15029
+ 14348 15032
= 15036 14372
= 15032 1
* 112 14324
* 1 15039
* 127 14349
* 5 15041
= 15042 59
= 15041 1
* 685 112
* 1127 127
= 15046 14186
refl 15045
law 15048
subst 15047 685 14324 14745 15049
= 1 15046
* 1127 1
* 127 629
= 15052 15053
all 14208
spec 86 112 2138
spec 15055 17 15056
spec 15054 112 15057
subst 15051 15045 15039 15058 15049
subst 15044 15045 14572 15050 15059
subst 15044 14572 14327 14586 15060
refl 15040
law 15062
subst 15043 15039 14327 15061 15063
* 14843 1
* 5 14194
= 15065 15066
spec 85 112 14191
spec 15067 14324 15068
subst 15038 15040 14328 15064 15069
refl 15035
law 15071
subst 15037 15029 14328 15070 15072
+ 1 15032
= 15033 15074
= 15031 1
* 1 148
* 5 146
= 15078 59
spec 14743 5 14744
refl 15077
law 15081
subst 15079 148 14322 15080 15082
spec 15067 5 15068
subst 15076 15077 14323 15083 15084
refl 15030
law 15086
subst 15075 15028 14323 15085 15087
subst 15034 15035 14993 15073 15088
* 14843 25
+ 15031 15065
= 15090 15091
* 17 229
* 15093 8
* 15093 5
* 15093 1
+ 15095 15096
= 15094 15097
all 15098
spec 74 7074 2138
spec 15099 5 15100
spec 15092 14324 15101
subst 15027 15030 14993 15089 15102
refl 15024
law 15104
subst 15026 15018 14993 15103 15105
+ 1 15021
= 15022 15107
refl 15019
law 15109
subst 15108 14734 14724 14739 15110
subst 15023 15024 14994 15106 15111
* 14844 1
+ 59 15065
= 15113 15114
spec 79 7074 13761
spec 15115 14389 15116
subst 14992 15019 14994 15112 15117
subst 14992 14994 14849 15017 15118
refl 14989
law 15120
subst 14991 14983 14849 15119 15121
+ 1 14986
= 14987 15123
= 14985 1
* 51 14324
+ 401 15126
* 51 14349
+ 8131 15128
= 15129 1
+ 5 15126
+ 17 15128
= 15132 25
spec 56 14324 2138
refl 15131
law 15135
subst 15133 15126 14324 15134 15136
+ 1 15128
= 15129 15138
spec 56 5 2138
refl 15127
law 15141
subst 15139 401 5 15140 15142
subst 15130 15131 14389 15137 15143
* 51 25
+ 8131 55
= 15145 15146
* 51 8
+ 401 55
= 15148 15149
all 15150
spec 74 51 2138
spec 15151 5 15152
spec 15147 14324 15153
subst 15125 15127 14389 15144 15154
refl 14984
law 15156
subst 15124 14982 14389 15155 15157
subst 14988 14989 14850 15122 15158
* 14845 1
+ 55 15113
= 15160 15161
spec 13853 14840 13854
spec 15162 14389 15163
subst 14847 14984 14850 15159 15164
subst 14847 14850 14771 14981 15165
* 14841 766
* 14845 14318
= 15168 15160
refl 15167
law 15170
subst 15169 766 14389 14749 15171
* 1 14318
= 14319 15173
= 946 1
+ 14840 51
+ 14844 51
= 15177 1
+ 51 7074
+ 1 15179
+ 5 530
+ 51 8
= 15181 15182
spec 34 1 2138
spec 33 51 15184
spec 15183 7074 15185
+ 7074 51
+ 1 15187
+ 14843 51
+ 5 15189
= 15190 8
+ 14843 1
+ 1 14843
= 15192 15193
spec 15 7074 2138
spec 15194 51 15195
refl 15188
law 15197
subst 15191 15187 15179 15196 15198
+ 14844 1
+ 5 15192
= 15200 15201
spec 22 7074 13631
spec 15202 51 15203
subst 15178 15188 15180 15199 15204
subst 15178 15180 14841 15186 15205
s 14840
= 1 15177
+ 14840 0
s 15209
+ 14844 0
s 15211
= 15212 193
add0 14840
law 15214
refl 15210
law 15216
subst 15213 15209 14840 15215 15217
addS 14840 0
law 15219
subst 15178 15210 15207 15218 15220
refl 15176
law 15222
subst 15208 15176 15207 15221 15223
= 946 193
= 869 1
* 14491 1
* 13830 5
= 15228 1
+ 55 629
+ 401 14547
= 15231 1
+ 1 629
+ 5 14547
= 15234 8
spec 14743 1 14744
refl 15233
law 15237
subst 15235 629 7074 15236 15238
+ 1 14547
= 15231 15240
refl 15230
law 15242
subst 15241 55 1 14253 15243
subst 15232 15233 14840 15239 15244
* 13830 1
+ 55 14194
= 15246 15247
spec 13853 112 13854
spec 15248 1 15249
subst 15229 15230 14840 15245 15250
= 869 64
refl 540
law 15253
subst 15252 239 14491 14717 15254
subst 15226 15227 14840 15251 15255
refl 765
law 15257
subst 15225 540 14840 15256 15258
subst 15175 15207 15176 15224 15259
subst 15175 15176 14841 15206 15260
refl 767
law 15262
subst 15174 765 14841 15261 15263
subst 14839 15167 14842 15172 15264
subst 14839 14842 14771 15166 15265
refl 768
law 15267
subst 14838 767 14771 15266 15268
subst 14321 14772 14334 14837 15269
subst 14321 14334 772 14767 15270
gen 15271
gen 15272
gen 15273
gen 15274
mp 777 14317 15275
intro 15276
imp 317 13068
all 15278
imp 15279 89
all 15280
imp 15281 89
imp 204 15282
all 15283
spec 15283 1 2138
spec 92 1 2138
mp 92 15285 15286
intro 15287
imp 539 13068
all 15289
imp 15290 89
all 15291
imp 15292 89
imp 219 15293
imp 15283 15294
all 15295
imp 419 755
all 15297
imp 15298 89
all 15299
imp 15300 89
imp 97 15301
ind 15283
* 6 112
s 15304
* 15305 1
* 555 0
s 15307
= 15306 15308
imp 15309 89
all 15310
imp 15311 89
imp 419 15312
all 15313
spec 15299 0 2138
mp 15314 15315 4741
intro 15316
intro 15317
mp 15302 15303 15318
spec 12304 5 12305
mp 102 15320 12307
mp 219 15321 2138
mp 204 2138 15322
* 275 17
s 15324
= 13078 15325
imp 15326 89
all 15327
imp 15328 89
imp 5193 15329
all 15330
imp 15331 89
all 15332
imp 15333 89
* 359 5
= 15335 13283
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
all 15340
= 169 112
imp 15342 89
all 15343
imp 15344 89
= 113 112
imp 15346 89
all 15347
imp 15348 89
* 821 5
= 15350 13294
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 1994 15357
imp 13222 15358
imp 11860 15359
imp 11853 15360
imp 11427 11902
imp 620 15362
all 15363
* 965 5
s 13319
= 15365 15366
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 219 15373
imp 11983 15374
imp 15364 15375
imp 11898 15376
all 15377
= 530 263
imp 15379 89
all 15380
imp 15381 89
= 59 449
imp 15383 89
all 15384
imp 15385 89
imp 700 15386
imp 620 15387
all 15388
* 2650 5
* 2155 1
s 15391
= 15390 15392
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 219 15399
imp 711 15400
imp 15389 15401
imp 15382 15402
all 15403
all 15404
spec 728 112 2138
spec 15405 17 15406
spec 15378 17 15407
spec 15361 5 15408
mp 696 15409 2138
mp 707 15410 2138
spec 92 17 2138
mp 15349 15411 15412
mp 15345 15413 2138
* 1102 17
s 15415
= 13426 15416
imp 15417 89
all 15418
imp 15419 89
imp 1354 15420
all 15421
imp 15422 89
all 15423
imp 15424 89
* 12144 1
* 1473 17
s 15427
= 15426 15428
imp 15429 89
all 15430
imp 15431 89
imp 1149 15432
all 15433
imp 15434 89
all 15435
imp 15436 89
* 127 15416
+ 15438 17
* 1102 15439
s 15440
= 13426 15441
imp 15442 89
all 15443
imp 15444 89
imp 1354 15445
all 15446
* 17 13283
+ 15448 1
spec 15435 15449 2138
* 2650 1
= 15451 5
imp 15452 89
all 15453
imp 15454 89
s 13502
* 13126 15456
* 112 15456
+ 15458 5
* 275 15459
s 15460
= 1 15441
* 1102 1
s 15463
* 127 15464
+ 15465 1
* 1102 15466
s 15467
* 13400 15464
= 15468 15469
* 1473 1
s 15471
* 5 15472
+ 15473 1
* 1473 15474
s 15475
* 1473 5
s 15477
* 15478 15472
= 15476 15479
all 15480
spec 738 275 2138
spec 15481 112 15482
spec 15470 5 15483
refl 15461
law 15485
subst 15462 15461 15457 15484 15486
* 13400 15416
= 13426 15488
imp 15489 89
all 15490
imp 15491 89
* 1473 229
s 15493
= 15451 15494
imp 15495 89
all 15496
imp 15497 89
* 15494 5
= 15451 15499
imp 15500 89
all 15501
imp 15502 89
imp 15498 15503
= 13352 17
imp 15505 89
all 15506
imp 15507 89
= 13352 69
imp 15509 89
all 15510
imp 15511 89
imp 15508 15512
all 15513
* 193 256
s 15515
spec 640 15516 2138
spec 15514 13126 15517
spec 15504 15456 15518
= 15426 15494
imp 15520 89
all 15521
imp 15522 89
imp 1014 15523
spec 15524 1 2138
mp 1175 15525 5268
mp 13430 15519 15526
mp 15492 2138 15527
intro 15528
* 1473 112
s 15530
* 15494 15531
= 15426 15532
imp 15533 89
all 15534
imp 15535 89
subst 4744 1 127 2138 4842
* 1457 1
= 15538 5
imp 15539 89
all 15540
imp 15541 89
* 15456 13126
= 1 15488
* 13400 1
* 1 13400
= 15545 15546
spec 66 13126 2138
spec 15547 15456 15548
refl 15457
law 15550
subst 15544 15457 15543 15549 15551
* 1086 1
= 15553 15416
imp 15554 89
all 15555
imp 15556 89
= 15538 15531
imp 15558 89
all 15559
imp 15560 89
* 15531 5
= 15538 15562
imp 15563 89
all 15564
imp 15565 89
imp 15561 15566
* 6059 1
= 15568 17
imp 15569 89
all 15570
imp 15571 89
= 15568 69
imp 15573 89
all 15574
imp 15575 89
imp 15572 15576
all 15577
spec 640 258 2138
spec 15578 15456 15579
spec 15567 13126 15580
* 258 17
= 15582 15456
spec 15555 17 2138
mp 15583 15584 2138
intro 15585
mp 15557 15581 15586
subst 15542 15543 15457 15552 15587
subst 15536 127 1 15537 15588
mp 15492 2138 15589
intro 15590
mp 5211 15529 15591
intro 15592
dne 15593
subst 15455 15457 15461 15487 15594
intro 15595
gen 15596
mp 15447 15450 15597
intro 15598
mp 15437 2138 15599
intro 15600
gen 15601
mp 15338 2138 15602
intro 15603
dne 15604
mp 15425 2138 15605
intro 15606
gen 15607
mp 15341 15414 15608
intro 15609
dne 15610
mp 15334 2138 15611
intro 15612
gen 15613
mp 15281 15323 15614
intro 15615
dne 15616
intro 15617
intro 15618
gen 15619
mp 15296 15319 15620
mp 15284 15288 15621
intro 15622
intro 15623
gen 15624
gen 15625
mp 764 15277 15626
intro 15627
* 17 10682
+ 15629 5
* 112 15630
s 15631
= 15632 1
* 17 17
* 5 15634
* 1 15635
* 1 17
+ 15637 14346
+ 15636 15638
+ 51 15639
s 685
* 15641 10682
= 1 15642
= 15642 1
+ 51 14346
+ 51 15637
* 15645 15646
+ 51 14324
+ 51 14322
* 15648 15649
= 15650 1
+ 15636 14346
+ 15646 15652
* 5 14327
+ 15654 14324
+ 15649 15655
= 15656 1
+ 15637 15652
+ 51 15658
+ 14322 15655
+ 51 15660
= 15661 530
+ 15654 1
+ 14322 15663
+ 14322 1
+ 15654 15665
= 15664 15666
+ 14347 8
+ 14347 1
+ 5 15669
= 15668 15670
all 15671
spec 34 15637 2138
spec 15672 15636 15673
spec 15667 14346 15674
refl 15659
law 15676
subst 15662 15658 15639 15675 15677
+ 15649 1
+ 51 15665
= 15679 15680
+ 13849 1
= 15682 15182
all 15683
spec 23 51 2138
spec 15684 15637 15685
spec 15681 15652 15686
subst 15657 15659 15640 15678 15687
* 51 15646
* 14346 15646
+ 15689 15690
* 51 15649
* 14324 15649
+ 15692 15693
= 15694 1
+ 15646 15690
+ 15649 15693
= 15697 15679
= 15693 1
+ 14346 15636
+ 14324 1
+ 1 14324
= 15701 15702
spec 15 14346 2138
spec 15703 15636 15704
* 14346 15637
+ 14644 15706
* 14324 51
* 14324 14322
+ 15708 15709
= 15710 1
+ 14346 15706
+ 14324 15709
= 15713 15701
= 15709 1
* 1 15634
* 5 15716
* 5 14326
* 17 15718
= 15719 1
* 64 15634
spec 14653 15634 14654
* 59 15634
* 69 14326
* 1 14326
= 15724 15725
= 70 15637
spec 66 5 2138
spec 15727 1 15728
refl 15723
law 15730
subst 15726 59 64 15729 15731
= 1 15724
* 148 1
* 112 59
= 15734 15735
all 15736
spec 86 5 2138
spec 15737 1 15738
spec 84 15634 15739
subst 15733 15723 15717 15740 15731
subst 15720 15723 15721 15732 15741
subst 15720 15721 15636 15722 15742
* 17 15637
* 5 15744
* 112 14322
* 17 15746
= 15747 70
= 15746 1
* 15637 17
* 14322 1
* 5 629
= 15751 15752
spec 85 17 14191
spec 15753 17 15754
* 70 17
* 148 112
= 15757 7074
= 629 7074
spec 66 17 2138
spec 15759 1 15760
refl 15756
law 15762
subst 15758 70 15637 15761 15763
= 1 15757
spec 14583 1 14584
spec 15736 17 15766
subst 15765 15756 15744 15767 15763
subst 15749 15756 15750 15764 15768
subst 15749 15750 15716 15755 15769
refl 15745
law 15771
subst 15748 15744 15716 15770 15772
* 17 629
= 14671 15774
spec 15737 17 15738
spec 15775 15637 15776
subst 15715 15745 15717 15773 15777
subst 15715 15717 15636 15743 15778
refl 15712
law 15780
subst 15714 15706 15636 15779 15781
+ 1 15709
= 15710 15783
spec 53 14346 2138
refl 15707
law 15786
subst 15784 14644 14346 15785 15787
subst 15711 15712 15700 15782 15788
* 14324 530
+ 15708 14671
= 15790 15791
* 14349 8
* 14349 5
+ 15794 14577
= 15793 15795
all 15796
spec 74 14346 2138
spec 15797 51 15798
spec 15792 15637 15799
subst 15699 15707 15700 15789 15800
subst 15699 15700 15652 15705 15801
refl 15696
law 15803
subst 15698 15690 15652 15802 15804
+ 1 15693
= 15694 15806
= 15692 1
* 51 51
* 51 15637
+ 15809 15810
* 51 14322
+ 15809 15812
= 15813 1
+ 51 15810
+ 51 15812
= 15816 530
spec 56 15637 2138
refl 15815
law 15819
subst 15817 15810 15637 15818 15820
+ 1 15812
= 15813 15822
spec 56 51 2138
refl 15811
law 15825
subst 15823 15809 51 15824 15826
subst 15814 15815 15646 15821 15827
* 51 530
+ 15809 55
= 15829 15830
spec 15151 51 15152
spec 15831 15637 15832
subst 15808 15811 15646 15828 15833
refl 15691
law 15835
subst 15807 15689 15646 15834 15836
subst 15695 15696 15653 15805 15837
* 15648 1
+ 55 14671
= 15839 15840
spec 13853 14346 13854
spec 15841 15646 15842
subst 15651 15691 15653 15838 15843
subst 15651 15653 15640 15688 15844
* 15645 730
* 15648 10682
= 15847 15839
= 10682 1
+ 15637 51
+ 1 14322
= 15665 15851
spec 15 15637 2138
spec 15852 51 15853
s 15637
+ 14322 51
= 1 15856
= 15856 1
+ 15637 0
s 15859
+ 14322 0
s 15861
= 15862 193
add0 15637
law 15864
refl 15860
law 15866
subst 15863 15859 15637 15865 15867
addS 15637 0
law 15869
subst 15858 15860 15855 15868 15870
refl 15850
law 15872
subst 15857 15850 15855 15871 15873
= 10682 193
refl 730
law 15876
subst 15875 70 15637 15761 15877
subst 15849 15855 15850 15874 15878
subst 15849 15850 15646 15854 15879
refl 15846
law 15881
subst 15848 730 15646 15880 15882
* 1 10682
= 15642 15884
= 15641 1
+ 14346 51
spec 15703 51 15704
s 14346
+ 14324 51
= 1 15890
= 15890 1
+ 14346 0
s 15893
+ 14324 0
s 15895
= 15896 193
add0 14346
law 15898
refl 15894
law 15900
subst 15897 15893 14346 15899 15901
addS 14346 0
law 15903
subst 15892 15894 15889 15902 15904
refl 15887
law 15906
subst 15891 15887 15889 15905 15907
= 15641 193
spec 15759 5 15760
refl 483
law 15911
subst 15909 69 14346 15910 15912
subst 15886 15889 15887 15908 15913
subst 15886 15887 15645 15888 15914
refl 735
law 15916
subst 15885 483 15645 15915 15917
subst 15644 15846 15647 15883 15918
subst 15644 15647 15640 15845 15919
subst 15643 735 15640 15920 15917
+ 15639 51
+ 14322 14324
+ 15654 15923
+ 15924 51
= 15925 1
+ 51 15638
+ 15636 15927
+ 15654 530
+ 51 15663
= 15929 15930
* 17 14352
+ 15932 8
+ 15932 1
+ 5 15934
= 15933 15935
all 15936
spec 34 15636 2138
spec 15937 51 15938
spec 15931 15638 15939
+ 15638 51
+ 15636 15941
+ 15923 51
+ 15654 15943
= 15944 15663
= 15943 1
+ 15637 15645
+ 14322 530
= 15948 15680
spec 15672 51 15673
spec 15949 14346 15950
+ 15637 15887
+ 14322 15890
= 15953 15665
refl 15952
law 15955
subst 15954 15887 15645 15888 15956
+ 15923 1
+ 14322 15701
= 15958 15959
+ 14347 5
+ 15961 1
= 15962 15668
all 15963
spec 23 15637 2138
spec 15964 14346 15965
spec 15960 51 15966
subst 15946 15952 15947 15957 15967
subst 15946 15947 15927 15951 15968
refl 15942
law 15970
subst 15945 15941 15927 15969 15971
+ 15924 1
+ 15654 15958
= 15973 15974
+ 15932 5
+ 15976 1
= 15977 15933
all 15978
spec 23 15636 2138
spec 15979 15638 15980
spec 15975 51 15981
subst 15926 15942 15928 15972 15982
subst 15926 15928 15640 15940 15983
s 15639
= 1 15925
+ 15639 0
s 15987
+ 15924 0
s 15989
= 15990 193
add0 15639
law 15992
refl 15988
law 15994
subst 15991 15987 15639 15993 15995
addS 15639 0
law 15997
subst 15926 15988 15985 15996 15998
refl 15922
law 16000
subst 15986 15922 15985 15999 16001
= 15632 193
= 15631 1
* 1 14346
+ 16005 5
+ 1 16006
* 17 16007
* 5 14324
+ 16009 17
+ 5 16010
* 112 16011
= 16012 1
* 17 16006
+ 70 16014
* 112 16010
+ 148 16016
= 16017 1
+ 15637 16014
+ 14322 16016
= 16020 15665
= 16016 1
* 17 16005
+ 16023 69
* 112 16009
+ 16025 685
= 16026 1
+ 15636 69
+ 15654 685
= 16029 15663
refl 16028
law 16031
subst 16030 69 14346 15910 16032
+ 1 685
= 16026 16034
= 16025 1
* 17 14346
* 1 16037
* 5 15039
= 16039 59
= 15039 1
* 14346 17
spec 15775 17 15776
* 69 17
= 15045 7074
refl 16044
law 16046
subst 16045 69 14346 15910 16047
= 1 15045
* 685 1
* 112 70
= 16050 16051
spec 14583 5 14584
spec 16052 17 16053
subst 16049 16044 16037 16054 16047
subst 16041 16044 16042 16048 16055
subst 16041 16042 15635 16043 16056
refl 16038
law 16058
subst 16040 16037 15635 16057 16059
* 15637 14346
spec 15753 14346 15754
* 70 14346
* 148 14324
= 16064 14325
refl 16063
law 16066
subst 16065 70 15637 15761 16067
= 1 16064
spec 15736 14346 15766
subst 16069 16063 16023 16070 16067
subst 16036 16063 16061 16068 16071
subst 16036 16061 16038 16062 16072
subst 16036 16038 15636 16060 16073
refl 16024
law 16075
subst 16035 16023 15636 16074 16076
subst 16027 16028 15652 16033 16077
+ 16009 1
* 112 16079
+ 16025 629
= 16080 16081
spec 14550 16005 14551
spec 16082 5 16083
subst 16022 16024 15652 16078 16084
refl 16019
law 16086
subst 16021 16014 15652 16085 16087
+ 1 16016
= 16017 16089
refl 16015
law 16091
subst 16090 70 15637 15761 16092
subst 16018 16019 15658 16088 16093
spec 14550 1 14551
spec 13697 16006 16095
subst 16013 16015 15658 16094 16096
subst 16013 15658 15639 15675 16097
= 15631 629
= 15630 1
+ 16006 1
+ 16010 5
= 16102 1
+ 16005 13
+ 16009 8
+ 5 16079
= 16105 16106
* 17 14349
+ 16108 8
+ 16108 1
+ 5 16110
= 16109 16111
all 16112
spec 34 16005 2138
spec 16113 1 16114
spec 16107 5 16115
+ 16005 8
+ 16009 18
= 16118 16079
refl 16117
law 16120
subst 16119 8 13 13898 16121
+ 16010 1
+ 16009 25
= 16123 16124
+ 16108 5
+ 16126 1
= 16127 16109
all 16128
spec 23 16005 2138
spec 16129 5 16130
spec 16125 1 16131
subst 16103 16117 16104 16122 16132
subst 16103 16104 16007 16116 16133
= 15630 13
= 15629 1
* 5 15646
* 17 15649
= 16138 1
+ 5 16005
spec 13041 16005 13042
* 5 15637
+ 13681 16142
* 17 14322
+ 13684 16144
= 16145 1
+ 5 16142
+ 17 16144
= 16148 25
= 16144 1
* 64 17
spec 14653 17 14654
* 59 17
* 69 112
= 16154 7074
refl 16153
law 16156
subst 16155 59 64 15729 16157
= 1 16154
spec 84 17 15739
subst 16159 16153 16142 16160 16157
subst 16150 16153 16151 16158 16161
subst 16150 16151 16005 16152 16162
refl 16147
law 16164
subst 16149 16142 16005 16163 16165
+ 1 16144
= 16145 16167
refl 16143
law 16169
subst 16168 13681 5 13707 16170
subst 16146 16147 16140 16166 16171
spec 13714 15637 13715
subst 16139 16143 16140 16172 16173
subst 16139 16140 16006 16141 16174
= 15629 70
refl 731
law 16177
subst 16176 730 15646 15880 16178
subst 16136 16137 16006 16175 16179
refl 732
law 16181
subst 16135 731 16006 16180 16182
subst 16100 16101 16007 16134 16183
refl 733
law 16185
subst 16099 732 16007 16184 16186
subst 16004 16008 15639 16098 16187
refl 734
law 16189
subst 16003 733 15639 16188 16190
subst 15633 15985 15922 16002 16191
subst 15633 15922 15640 15984 16192
subst 15633 15640 735 15921 16193
gen 16194
gen 16195
gen 16196
mp 739 15628 16197
intro 16198
* 319 5
* 258 1
s 16201
= 16200 16202
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
= 58 229
imp 16210 89
all 16211
spec 11859 193 2138
spec 534 1 2138
mp 534 16213 16214
imp 924 186
imp 357 16216
spec 4730 17 4731
spec 16217 112 16218
+ 193 5
= 16220 17
spec 315 5 2138
+ 6 17
= 16223 1
+ 51 13
+ 168 5
= 1 16226
= 16226 1
+ 51 17
+ 16229 5
= 16230 1
+ 51 18
= 16232 530
refl 15182
law 16234
subst 16233 8 13 13898 16235
+ 16229 1
+ 51 25
= 16237 16238
spec 15684 5 15685
spec 16239 1 16240
subst 16231 15182 16225 16236 16241
= 16226 13
= 168 1
+ 5 51
spec 13041 51 13042
+ 17 51
= 1 16247
= 16247 1
s 289
s 2764
= 16251 193
refl 16250
law 16253
subst 16252 289 5 2859 16254
addS 5 0
law 16256
subst 16249 16250 6 16255 16257
refl 16245
law 16259
subst 16248 16245 6 16258 16260
subst 16244 16245 13849 16246 16261
refl 7
law 16263
subst 16243 6 13849 16262 16264
subst 16228 15682 16225 16242 16265
subst 16227 7 16225 16266 16264
+ 530 5
spec 15684 1 15685
spec 15683 5 16269
= 16223 42
= 6 1
+ 1 51
spec 15 1 2138
spec 14 51 16274
= 1 16245
= 16245 1
s 292
= 16250 193
refl 16278
law 16280
subst 16279 292 1 2848 16281
addS 1 0
law 16283
subst 16277 16278 193 16282 16284
refl 16273
law 16286
subst 16276 16273 193 16285 16287
subst 16272 16273 530 16275 16288
refl 16220
law 16290
subst 16271 193 530 16289 16291
subst 16224 16268 16225 16270 16292
subst 16224 16225 7 16267 16293
subst 16224 7 17 2138 16294
mp 16221 16222 16295
intro 16296
mp 317 16219 16297
mp 9417 16298 2138
mp 1994 16215 16299
* 2060 5
s 15553
= 16301 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
* 319 1
* 318 318
* 318 16311
s 16312
= 16310 16313
imp 16314 89
all 16315
= 530 318
imp 16317 89
all 16318
imp 16319 89
spec 683 373 2138
= 530 869
imp 16322 89
all 16323
imp 16324 89
imp 620 16325
imp 13230 16326
spec 627 168 2138
spec 16327 229 16328
mp 13226 16329 13261
mp 11898 16330 2138
mp 16320 16321 16331
* 3158 5
s 15538
= 16333 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
* 255 17
* 255 2059
* 16342 16343
+ 16344 5
* 2060 16345
= 16346 16302
imp 16347 89
all 16348
imp 16349 89
* 239 318
* 1976 16351
+ 16352 1
spec 16339 16353 2138
* 319 16353
* 258 16352
s 16356
= 16355 16357
spec 16348 16352 2138
= 16346 1
* 319 16352
+ 16361 16310
* 2060 16344
+ 16363 16301
= 16364 1
+ 16361 16313
* 2059 2059
* 2059 16367
s 16368
+ 16363 16369
= 16370 1
* 820 16352
s 16372
+ 16361 16373
* 1568 16344
s 16375
+ 16363 16376
= 16377 1
+ 319 820
* 16379 16352
s 16380
+ 2060 1568
* 16382 16344
s 16383
* 1 16344
s 16385
= 16384 16386
= 1 1086
= 1086 1
+ 239 168
* 16390 256
s 16391
+ 255 239
* 16393 263
s 16394
= 16395 1
+ 318 820
s 16397
= 1 16382
+ 2060 1
+ 2059 1
s 16401
= 16400 16402
spec 11 318 2138
spec 16403 820 16404
refl 16379
law 16406
subst 16399 16379 16398 16405 16407
= 16395 193
* 16393 1
+ 872 540
= 16410 16411
+ 273 5
* 16413 1
+ 12507 59
= 16414 16415
all 16416
spec 80 239 2138
spec 16417 168 16418
spec 16412 256 16419
refl 16392
law 16421
subst 16409 16391 16397 16420 16422
subst 16396 16398 16379 16408 16423
* 1 263
s 16425
= 1086 16426
+ 239 17
s 16428
= 1 16393
addS 239 17
law 16431
refl 16390
law 16433
subst 16430 16390 16429 16432 16434
= 273 193
+ 255 112
= 1 16437
refl 16428
law 16439
subst 16438 16428 127 2138 16440
refl 255
law 16442
subst 16436 127 16428 16441 16443
subst 13861 16429 16390 16435 16444
refl 258
law 16446
subst 16427 255 16390 16445 16447
subst 16389 16392 16379 16424 16448
subst 16388 258 16379 16449 16447
refl 16381
law 16451
subst 16387 16379 258 16450 16452
+ 16361 16372
s 16454
+ 16363 16375
s 16456
= 16457 193
= 1 16383
* 16382 1
* 2060 1
* 1568 1
+ 16461 16462
= 16460 16463
+ 3158 5
* 16465 1
* 3158 1
+ 16467 59
= 16466 16468
all 16469
spec 80 319 2138
spec 16470 820 16471
spec 16464 16352 16472
refl 16380
law 16474
subst 16459 16380 16454 16473 16475
refl 16455
law 16477
subst 16458 16454 16380 16476 16478
addS 16361 16372
law 16480
subst 16378 16455 16381 16479 16481
subst 16378 16381 16357 16453 16482
+ 16363 193
= 16370 16484
= 1 16375
= 16375 1
* 168 1976
* 256 16351
* 16488 16489
* 263 16343
* 1 16491
= 16492 16368
* 239 16342
= 1 16494
= 16494 1
* 168 5
* 239 16497
* 239 17
* 255 16499
= 16500 872
refl 16498
law 16502
subst 16501 16497 256 2138 16503
+ 16009 14322
+ 14346 16505
+ 5 16506
= 1 16500
= 16500 1
+ 5 14346
* 14491 16510
* 13830 14329
= 16512 1
+ 16510 16505
+ 14329 1
+ 17 15701
= 16515 16516
spec 13588 14346 13589
spec 16517 16505 16518
* 51 16510
* 112 16510
+ 16520 16521
* 51 14329
* 127 14329
+ 16523 16524
= 16525 1
+ 16510 16521
+ 14329 16524
= 16528 16515
= 16524 1
+ 14322 16009
+ 1 14347
= 15669 16532
spec 15 14322 2138
spec 16533 16009 16534
* 112 14346
+ 148 16536
* 127 14324
+ 146 16538
= 16539 1
+ 14322 16536
+ 14347 16538
= 16542 15669
= 16538 1
* 5 685
* 17 1127
= 16546 70
refl 16545
law 16548
subst 16547 685 14324 14745 16549
* 14322 17
* 14347 1
* 17 14194
= 16552 16553
spec 15737 112 15738
spec 16554 17 16555
* 148 17
* 146 112
= 16558 7074
refl 16557
law 16560
subst 16559 148 14322 15080 16561
= 1 16558
* 146 1
* 127 70
= 16564 16565
spec 15055 5 15056
spec 16566 17 16567
subst 16563 16557 16536 16568 16561
subst 16544 16557 16551 16562 16569
subst 16544 16551 16545 16556 16570
subst 16544 16545 16009 16550 16571
refl 16541
law 16573
subst 16543 16536 16009 16572 16574
+ 1 16538
= 16539 16576
refl 16537
law 16578
subst 16577 148 14322 15080 16579
subst 16540 16541 16531 16575 16580
* 127 25
+ 146 14194
= 16582 16583
* 229 8
+ 14196 13846
= 16585 16586
all 16587
spec 74 112 2138
spec 16588 5 16589
spec 16584 14346 16590
subst 16530 16537 16531 16581 16591
subst 16530 16531 16505 16535 16592
refl 16527
law 16594
subst 16529 16521 16505 16593 16595
+ 1 16524
= 16525 16597
= 16523 1
* 51 14346
+ 401 16600
+ 8131 15126
= 16602 1
+ 5 16600
+ 17 15126
= 16605 25
spec 56 14346 2138
refl 16604
law 16608
subst 16606 16600 14346 16607 16609
+ 1 15126
= 16602 16611
refl 16601
law 16613
subst 16612 401 5 15140 16614
subst 16603 16604 16510 16610 16615
spec 15147 14346 15153
subst 16599 16601 16510 16616 16617
refl 16522
law 16619
subst 16598 16520 16510 16618 16620
subst 16526 16527 16514 16596 16621
spec 15248 16510 15249
subst 16513 16522 16514 16622 16623
subst 16513 16514 16507 16519 16624
* 14491 16497
* 13830 16499
= 16627 15246
= 16499 1
* 16229 5
* 14491 17
= 16631 1
+ 401 69
+ 8131 685
= 16634 1
+ 5 69
+ 17 685
= 16637 25
refl 16636
law 16639
subst 16638 69 14346 15910 16640
= 16634 16034
refl 16633
law 16643
subst 16642 401 5 15140 16644
subst 16635 16636 16510 16641 16645
= 15227 15230
spec 13853 17 13854
spec 16647 5 16648
subst 16632 16633 16510 16646 16649
= 16499 15637
= 239 1
spec 11534 51 11535
= 1 14699
= 14699 1
= 14704 193
add0 17
law 16657
refl 16251
law 16659
subst 16656 2764 17 16658 16660
addS 17 0
law 16662
subst 16655 16251 168 16661 16663
refl 16247
law 16665
subst 16654 16247 168 16664 16666
subst 16652 16247 16229 16653 16667
refl 16497
law 16669
subst 16651 168 16229 16668 16670
subst 16629 16630 16510 16650 16671
refl 16626
law 16673
subst 16628 16497 16510 16672 16674
* 1 16499
= 16500 16676
subst 16677 239 14491 14717 16503
subst 16509 16626 16511 16675 16678
subst 16509 16511 16507 16625 16679
subst 16508 16498 16507 16680 16503
+ 5 14322
* 16229 16682
+ 17 14347
* 14491 16684
= 16685 1
+ 14346 16009
+ 16682 16687
+ 14324 16108
+ 16684 16689
= 16690 1
+ 14322 16687
+ 5 16692
+ 14347 16689
+ 17 16694
= 16695 25
= 16694 1
+ 14346 16531
+ 14347 16108
+ 14324 16699
= 16700 15701
refl 16698
law 16702
subst 16701 16531 16505 16535 16703
+ 14347 15701
+ 14324 15669
= 16705 16706
+ 14462 8
+ 14462 1
+ 5 16709
= 16708 16710
all 16711
spec 34 14322 2138
spec 16712 14346 16713
spec 16707 16009 16714
subst 16697 16698 16506 16704 16715
refl 16693
law 16717
subst 16696 16692 16506 16716 16718
+ 16684 1
+ 17 15669
= 16720 16721
spec 13588 14322 13589
spec 16722 16687 16723
subst 16691 16693 16507 16719 16724
* 51 16682
* 17 16682
+ 16726 16727
* 51 16684
* 112 16684
+ 16729 16730
= 16731 1
+ 16682 16727
+ 16684 16730
= 16734 16720
= 16730 1
+ 69 16144
* 112 14347
+ 685 16738
= 16739 1
+ 14346 16144
+ 14324 16738
= 16742 15701
= 16738 1
* 14346 112
spec 15775 112 15776
* 685 127
= 16747 14186
refl 16154
law 16749
subst 16748 69 14346 15910 16750
= 1 16747
spec 16052 112 16053
subst 16752 16154 16144 16753 16750
subst 16744 16154 16745 16751 16754
subst 16744 16745 16009 16746 16755
refl 16741
law 16757
subst 16743 16144 16009 16756 16758
+ 1 16738
= 16739 16760
refl 16737
law 16762
subst 16761 69 14346 15910 16763
subst 16740 16741 16687 16759 16764
* 112 25
+ 685 629
= 16766 16767
spec 14550 5 14551
spec 16768 14322 16769
subst 16736 16737 16687 16765 16770
refl 16733
law 16772
subst 16735 16727 16687 16771 16773
+ 1 16730
= 16731 16775
= 16729 1
+ 401 15812
* 51 14347
+ 8131 16779
= 16780 1
+ 5 15812
+ 17 16779
= 16783 25
spec 56 14322 2138
refl 16782
law 16786
subst 16784 15812 14322 16785 16787
+ 1 16779
= 16780 16789
refl 16778
law 16791
subst 16790 401 5 15140 16792
subst 16781 16782 16682 16788 16793
spec 15147 14322 15153
subst 16777 16778 16682 16794 16795
refl 16728
law 16797
subst 16776 16726 16682 16796 16798
subst 16732 16733 16688 16774 16799
spec 16647 16682 16648
subst 16686 16728 16688 16800 16801
subst 16686 16688 16507 16725 16802
* 16229 1976
* 14491 16342
= 16805 15227
= 16342 1
* 14491 5
* 13830 17
= 16809 1
+ 401 148
+ 8131 146
= 16812 1
+ 5 148
+ 17 146
= 16815 25
refl 16814
law 16817
subst 16816 148 14322 15080 16818
+ 1 146
= 16812 16820
refl 16811
law 16822
subst 16821 401 5 15140 16823
subst 16813 16814 16682 16819 16824
spec 15248 5 15249
subst 16810 16811 16682 16825 16826
= 16342 15637
refl 1976
law 16829
subst 16828 239 14491 14717 16830
subst 16807 16808 16682 16827 16831
refl 16804
law 16833
subst 16806 1976 16682 16832 16834
* 1 16342
= 16494 16836
refl 16488
law 16838
subst 16837 168 16229 16668 16839
subst 16496 16804 16683 16835 16840
subst 16496 16683 16507 16803 16841
subst 16496 16507 16498 16681 16842
subst 16496 16498 318 16504 16843
subst 16495 16488 318 16844 16839
* 2059 1
= 16846 16368
= 1 16491
= 16491 1
* 256 239
* 16850 318
* 263 255
* 16852 2059
* 1 2059
= 16853 16854
* 263 1
= 16856 16425
spec 66 256 2138
spec 16857 239 16858
refl 16851
law 16860
subst 16855 16850 318 16859 16861
= 1 16853
* 16852 1
* 263 872
= 16864 16865
* 10919 1
* 449 59
= 16867 16868
all 16869
spec 86 256 2138
spec 16870 239 16871
spec 16866 318 16872
subst 16863 16851 16489 16873 16861
subst 16849 16851 16311 16862 16874
refl 16489
law 16876
subst 16848 16489 16311 16875 16877
refl 16312
law 16879
subst 16847 16311 16489 16878 16880
subst 16493 318 16488 16845 16881
* 16342 1
* 1568 16883
* 16494 16856
= 16884 16885
* 2139 59
* 449 1
* 869 16888
= 16887 16889
all 16890
* 12504 59
* 996 70
= 16892 16893
all 16894
all 16895
spec 691 168 2138
spec 16896 256 16897
spec 16891 1976 16898
spec 16886 16351 16899
subst 16487 16490 16312 16882 16900
refl 16372
law 16902
subst 16486 16372 16312 16901 16903
refl 16366
law 16905
subst 16485 16312 16372 16904 16906
subst 16371 16374 16357 16483 16907
+ 16363 1
= 16364 16909
refl 16362
law 16911
subst 16910 16310 16313 2138 16912
subst 16365 16366 16357 16908 16913
+ 16344 1
* 2060 16915
+ 16363 16461
= 16916 16917
* 3158 8
+ 16333 16467
= 16919 16920
all 16921
spec 74 319 2138
spec 16922 16352 16923
spec 16918 1 16924
subst 16360 16362 16357 16914 16925
mp 16358 16359 16926
intro 16927
mp 16350 16354 16928
intro 16929
mp 16341 2138 16930
intro 16931
gen 16932
mp 16316 16332 16933
intro 16934
dne 16935
mp 16309 2138 16936
intro 16937
gen 16938
mp 16212 16300 16939
intro 16940
dne 16941
mp 16209 2138 16942
intro 16943
gen 16944
mp 218 2138 16945
intro 16946
dne 16947
intro 16948
intro 16949
intro 16950
intro 16951
gen 16952
gen 16953
gen 16954
gen 16955
mp 729 16199 16956
intro 16957
* 1127 69
= 16959 1
* 112 83
* 112 69
* 127 16962
= 16963 1
* 112 14652
* 146 148
= 1 16966
spec 16566 70 16567
refl 687
law 16969
subst 16967 687 16965 16968 16970
= 16963 14194
= 16962 1
* 17 148
= 1 16974
= 16974 1
= 16974 70
refl 14652
law 16978
subst 16977 70 15637 15761 16979
subst 16976 16142 16005 16163 16980
subst 16975 14652 16005 16981 16979
* 17 64
= 16536 1
* 1 69
= 16545 59
refl 16985
law 16987
subst 16986 69 14346 15910 16988
* 15637 5
spec 15753 5 15754
* 70 5
= 16557 15637
refl 16992
law 16994
subst 16993 70 15637 15761 16995
= 1 16557
spec 15736 5 15766
subst 16997 16992 16983 16998 16995
subst 16984 16992 16990 16996 16999
subst 16984 16990 16985 16991 17000
subst 16984 16985 16005 16989 17001
= 16962 629
refl 83
law 17004
subst 17003 59 64 15729 17005
subst 16973 16983 16005 17002 17006
subst 16973 16005 14652 16982 17007
refl 16961
law 17009
subst 16972 83 14652 17008 17010
subst 16964 16965 687 16971 17011
spec 15054 59 15057
subst 16960 16961 687 17012 17013
gen 17014
gen 17015
gen 17016
gen 17017
mp 692 16958 17018
intro 17019
spec 674 1 2138
mp 620 17021 2138
* 168 1
* 17 15634
s 17024
= 17023 17025
imp 17026 89
all 17027
imp 17028 89
s 59
* 6 17030
= 17031 678
spec 17027 17030 2138
s 64
* 193 17034
* 1 1
* 1 17036
s 17037
= 17035 17038
subst 2763 5 193 2138 2785
s 6
* 6 5
s 17042
* 17041 17043
= 17044 1
+ 17036 17037
+ 17036 17046
+ 17036 17047
+ 1 17048
+ 1 17049
+ 1 17050
+ 51 17051
+ 51 17052
* 193 193
* 193 17054
s 17055
* 6 6
* 6 17057
s 17058
= 1 17059
= 17059 1
+ 17052 51
+ 676 677
+ 676 17063
+ 676 17064
+ 5 17065
+ 5 17066
+ 5 17067
+ 51 17068
+ 17069 51
= 17070 1
+ 17051 51
+ 51 17072
+ 17068 51
+ 51 17074
= 17075 530
= 17074 1
+ 51 17050
+ 1 17078
spec 15183 17050 15185
+ 17050 51
+ 1 17081
+ 17067 51
+ 5 17083
= 17084 8
= 17083 1
+ 51 17049
+ 1 17087
spec 15183 17049 15185
+ 17049 51
+ 1 17090
+ 17066 51
+ 5 17092
= 17093 8
= 17092 1
+ 51 17048
+ 1 17096
spec 15183 17048 15185
+ 17048 51
+ 1 17099
+ 17065 51
+ 5 17101
= 17102 8
= 17101 1
+ 51 17047
+ 17036 17105
+ 676 530
+ 676 1
+ 51 17108
= 17107 17109
+ 15634 8
+ 15634 1
+ 5 17112
= 17111 17113
all 17114
spec 34 17036 2138
spec 17115 51 17116
spec 17110 17047 17117
+ 17047 51
+ 17036 17119
+ 17064 51
+ 676 17121
= 17122 17108
= 17121 1
+ 51 17046
+ 17036 17125
spec 17110 17046 17117
+ 17046 51
+ 17036 17128
+ 17063 51
+ 676 17130
= 17131 17108
= 17130 1
+ 51 17037
+ 17036 17134
spec 17110 17037 17117
+ 17037 51
+ 17036 17137
+ 677 51
+ 676 17139
= 17140 17108
+ 677 1
+ 1 677
= 17142 17143
spec 15 17037 2138
spec 17144 51 17145
refl 17138
law 17147
subst 17141 17137 17134 17146 17148
+ 17063 1
+ 676 17142
= 17150 17151
+ 15634 5
+ 17153 1
= 17154 17111
all 17155
spec 23 17036 2138
spec 17156 17037 17157
spec 17152 51 17158
subst 17133 17138 17135 17149 17159
subst 17133 17135 17125 17136 17160
refl 17129
law 17162
subst 17132 17128 17125 17161 17163
+ 17064 1
+ 676 17150
= 17165 17166
spec 17156 17046 17157
spec 17167 51 17168
subst 17124 17129 17126 17164 17169
subst 17124 17126 17105 17127 17170
refl 17120
law 17172
subst 17123 17119 17105 17171 17173
+ 17065 1
+ 676 17165
= 17175 17176
spec 17156 17047 17157
spec 17177 51 17178
subst 17104 17120 17106 17174 17179
subst 17104 17106 17096 17118 17180
refl 17100
law 17182
subst 17103 17099 17096 17181 17183
+ 17066 1
+ 5 17175
= 17185 17186
spec 22 17048 13631
spec 17187 51 17188
subst 17095 17100 17097 17184 17189
subst 17095 17097 17087 17098 17190
refl 17091
law 17192
subst 17094 17090 17087 17191 17193
+ 17067 1
+ 5 17185
= 17195 17196
spec 22 17049 13631
spec 17197 51 17198
subst 17086 17091 17088 17194 17199
subst 17086 17088 17078 17089 17200
refl 17082
law 17202
subst 17085 17081 17078 17201 17203
+ 17068 1
+ 5 17195
= 17205 17206
spec 22 17050 13631
spec 17207 51 17208
subst 17077 17082 17079 17204 17209
subst 17077 17079 17052 17080 17210
refl 17073
law 17212
subst 17076 17072 17052 17211 17213
+ 17069 1
+ 51 17205
= 17215 17216
spec 15684 17051 15685
spec 17217 51 17218
subst 17071 17073 17053 17214 17219
s 17052
= 1 17070
+ 17052 0
s 17223
+ 17069 0
s 17225
= 17226 193
add0 17052
law 17228
refl 17224
law 17230
subst 17227 17223 17052 17229 17231
addS 17052 0
law 17233
subst 17071 17224 17221 17232 17234
refl 17062
law 17236
subst 17222 17062 17221 17235 17237
= 17059 193
= 17058 1
+ 1 17036
+ 1 17241
+ 51 17242
* 530 17243
+ 5 676
+ 5 17245
+ 51 17246
* 13849 17247
= 17248 1
+ 1 17047
+ 17243 17250
+ 5 17064
+ 17247 17252
= 17253 1
+ 17242 17250
+ 51 17255
+ 17246 17252
+ 51 17257
= 17258 530
= 17257 1
+ 17241 17250
+ 1 17261
+ 17245 17252
+ 5 17263
= 17264 8
= 17263 1
+ 17036 17250
+ 1 17267
+ 676 17252
+ 5 17269
= 17270 8
+ 676 8
+ 5 17108
= 17272 17273
spec 17115 1 17116
spec 17274 17047 17275
refl 17268
law 17277
subst 17271 17267 17049 17276 17278
+ 17245 1
= 17280 17273
spec 22 17036 13631
spec 17281 17250 17282
subst 17266 17268 17050 17279 17283
refl 17262
law 17285
subst 17265 17261 17050 17284 17286
+ 17246 1
+ 5 17280
= 17288 17289
spec 22 17241 13631
spec 17290 17250 17291
subst 17260 17262 17051 17287 17292
refl 17256
law 17294
subst 17259 17255 17051 17293 17295
+ 17247 1
+ 51 17288
= 17297 17298
spec 15684 17242 15685
spec 17299 17250 17300
subst 17254 17256 17052 17296 17301
* 51 17243
* 1 17243
+ 17303 17304
* 51 17247
* 5 17247
+ 17306 17307
= 17308 1
+ 17243 17304
+ 17247 17307
= 17311 17297
= 17307 1
* 1 17242
+ 52 17314
* 5 17246
+ 13681 17316
= 17317 1
+ 1 17314
+ 5 17316
= 17320 8
= 17316 1
* 1 17241
+ 17036 17323
* 5 17245
+ 676 17325
= 17326 17108
* 5 8
+ 676 59
= 17328 17329
spec 73 1 13735
spec 17330 17036 17331
refl 17324
law 17333
subst 17327 17323 17046 17332 17334
spec 17330 17241 17331
subst 17322 17324 17047 17335 17336
refl 17319
law 17338
subst 17321 17314 17047 17337 17339
+ 1 17316
= 17317 17341
refl 17315
law 17343
subst 17342 52 1 13743 17344
subst 17318 17319 17250 17340 17345
spec 13750 17242 13751
subst 17313 17315 17250 17346 17347
refl 17310
law 17349
subst 17312 17304 17250 17348 17350
+ 1 17307
= 17308 17352
= 17306 1
* 51 17242
+ 15809 17355
* 51 17246
+ 15809 17357
= 17358 1
+ 51 17355
+ 51 17357
= 17361 530
= 17357 1
* 51 17241
+ 55 17364
* 51 17245
+ 401 17366
= 17367 1
+ 1 17364
+ 5 17366
= 17370 8
= 17366 1
* 51 17036
+ 55 17373
* 51 676
+ 401 17375
= 17376 1
+ 1 17373
+ 5 17375
= 17379 8
spec 56 17036 2138
refl 17378
law 17382
subst 17380 17373 17036 17381 17383
+ 1 17375
= 17376 17385
refl 17374
law 17387
subst 17386 55 1 14253 17388
subst 17377 17378 17241 17384 17389
spec 15151 1 15152
spec 15150 17036 17391
subst 17372 17374 17241 17390 17392
refl 17369
law 17394
subst 17371 17364 17241 17393 17395
+ 1 17366
= 17367 17397
refl 17365
law 17399
subst 17398 55 1 14253 17400
subst 17368 17369 17242 17396 17401
spec 15150 17241 17391
subst 17363 17365 17242 17402 17403
refl 17360
law 17405
subst 17362 17355 17242 17404 17406
+ 1 17357
= 17358 17408
refl 17356
law 17410
subst 17409 15809 51 15824 17411
subst 17359 17360 17243 17407 17412
spec 15831 17242 15832
subst 17354 17356 17243 17413 17414
refl 17305
law 17416
subst 17353 17303 17243 17415 17417
subst 17309 17310 17251 17351 17418
spec 13853 1 13854
spec 13852 17243 17420
subst 17249 17305 17251 17419 17421
subst 17249 17251 17052 17302 17422
* 530 17054
* 13849 17057
= 17425 13850
= 17057 1
* 530 530
* 13849 13849
= 17429 1
+ 530 17241
spec 15683 17241 16269
* 1 530
+ 15829 17433
* 51 13849
* 5 13849
+ 17435 17436
= 17437 1
+ 530 17433
+ 13849 17436
= 17440 15682
= 17436 1
+ 52 17036
+ 13681 676
+ 1 676
= 17444 17445
refl 17443
law 17447
subst 17446 52 1 13743 17448
spec 13750 1 13751
subst 17442 17443 17241 17449 17450
refl 17439
law 17452
subst 17441 17433 17241 17451 17453
+ 1 17436
= 17437 17455
= 17435 1
+ 15809 401
= 17458 1
+ 51 55
+ 51 401
= 17461 530
refl 17460
law 17463
subst 17462 55 1 14253 17464
+ 1 401
= 17458 17466
refl 15830
law 17468
subst 17467 15809 51 15824 17469
subst 17459 17460 530 17465 17470
spec 15831 1 15832
subst 17457 15830 530 17471 17472
refl 17434
law 17474
subst 17456 15829 530 17473 17475
subst 17438 17439 17431 17454 17476
spec 13852 530 17420
subst 17430 17434 17431 17477 17478
subst 17430 17431 17243 17432 17479
* 530 193
* 13849 6
= 17482 13850
refl 17481
law 17484
subst 17483 193 530 16289 17485
* 1 6
= 17057 17487
refl 17054
law 17489
subst 17488 193 530 16289 17490
subst 17427 17481 17428 17486 17491
subst 17427 17428 17243 17480 17492
refl 17424
law 17494
subst 17426 17054 17243 17493 17495
* 1 17057
= 17058 17497
refl 17055
law 17499
subst 17498 193 530 16289 17500
subst 17240 17424 17244 17496 17501
subst 17240 17244 17052 17423 17502
refl 17056
law 17504
subst 17239 17055 17052 17503 17505
subst 17061 17221 17062 17238 17506
subst 17061 17062 17053 17220 17507
subst 17060 17056 17053 17508 17505
+ 51 530
+ 51 17241
* 17510 17511
+ 51 13849
+ 51 17245
* 17513 17514
= 17515 1
+ 1 17250
+ 51 17517
+ 17511 17518
+ 5 17252
+ 51 17520
+ 17514 17521
= 17522 1
+ 17241 17518
+ 51 17524
+ 17245 17521
+ 51 17526
= 17527 530
= 17526 1
+ 17036 17518
+ 1 17530
+ 676 17521
+ 5 17532
= 17533 8
= 17532 1
+ 17036 17517
+ 51 17536
+ 676 17520
+ 51 17538
= 17539 530
= 17538 1
spec 17274 17250 17275
subst 17541 17268 17050 17279 17542
refl 17537
law 17544
subst 17540 17536 17050 17543 17545
spec 17110 17517 17117
subst 17535 17537 17078 17546 17547
refl 17531
law 17549
subst 17534 17530 17078 17548 17550
spec 17281 17518 17282
subst 17529 17531 17079 17551 17552
subst 17529 17079 17052 17080 17553
refl 17525
law 17555
subst 17528 17524 17052 17554 17556
+ 17514 1
+ 51 17280
= 17558 17559
spec 15684 17241 15685
spec 17560 17518 17561
subst 17523 17525 17053 17557 17562
* 51 17511
* 530 17511
+ 17564 17565
* 51 17514
* 13849 17514
+ 17567 17568
= 17569 1
+ 17511 17565
+ 17514 17568
= 17572 17558
= 17568 1
+ 1 17046
+ 17511 17575
+ 5 17063
+ 17514 17577
= 17578 1
+ 17241 17575
+ 51 17580
+ 17245 17577
+ 51 17582
= 17583 530
= 17582 1
+ 17036 17575
+ 1 17586
+ 676 17577
+ 5 17588
= 17589 8
spec 17274 17046 17275
refl 17587
law 17592
subst 17590 17586 17250 17591 17593
spec 17281 17575 17282
subst 17585 17587 17517 17594 17595
refl 17581
law 17597
subst 17584 17580 17517 17596 17598
spec 17560 17575 17561
subst 17579 17581 17518 17599 17600
* 1 17511
+ 17564 17602
* 5 17514
+ 17567 17604
= 17605 1
+ 17511 17602
+ 17514 17604
= 17608 17558
= 17604 1
+ 52 17323
+ 13681 17325
= 17612 1
+ 1 17323
+ 5 17325
= 17615 8
refl 17614
law 17617
subst 17616 17323 17046 17332 17618
+ 1 17325
= 17612 17620
refl 17611
law 17622
subst 17621 52 1 13743 17623
subst 17613 17614 17575 17619 17624
spec 13750 17241 13751
subst 17610 17611 17575 17625 17626
refl 17607
law 17628
subst 17609 17602 17575 17627 17629
+ 1 17604
= 17605 17631
= 17567 1
+ 15809 17364
+ 15809 17366
= 17635 1
+ 51 17364
+ 51 17366
= 17638 530
refl 17637
law 17640
subst 17639 17364 17241 17393 17641
= 17635 17397
refl 17634
law 17644
subst 17643 15809 51 15824 17645
subst 17636 17637 17511 17642 17646
spec 15831 17241 15832
subst 17633 17634 17511 17647 17648
refl 17603
law 17650
subst 17632 17564 17511 17649 17651
subst 17606 17607 17576 17630 17652
spec 13852 17511 17420
subst 17574 17603 17576 17653 17654
subst 17574 17576 17518 17601 17655
refl 17571
law 17657
subst 17573 17565 17518 17656 17658
+ 1 17568
= 17569 17660
refl 17566
law 17662
subst 17661 17564 17511 17649 17663
subst 17570 17571 17519 17659 17664
* 17513 1
+ 55 13850
= 17666 17667
spec 13853 530 13854
spec 17668 17511 17669
subst 17516 17566 17519 17665 17670
subst 17516 17519 17053 17563 17671
* 193 1
s 17673
* 17510 17674
* 17513 17043
= 17676 17666
= 17043 1
+ 17241 51
+ 17245 51
= 17680 1
+ 51 17036
+ 1 17682
spec 15183 17036 15185
+ 17036 51
+ 1 17685
+ 676 51
+ 5 17687
= 17688 8
= 17108 17445
spec 15 17036 2138
spec 17690 51 17691
refl 17686
law 17693
subst 17689 17685 17682 17692 17694
spec 17281 51 17282
subst 17681 17686 17683 17695 17696
subst 17681 17683 17511 17684 17697
s 17241
= 1 17680
+ 17241 0
s 17701
+ 17245 0
s 17703
= 17704 193
add0 17241
law 17706
refl 17702
law 17708
subst 17705 17701 17241 17707 17709
addS 17241 0
law 17711
subst 17681 17702 17699 17710 17712
refl 17679
law 17714
subst 17700 17679 17699 17713 17715
= 17043 193
= 17042 1
* 530 1
* 13849 5
= 17720 1
+ 55 17036
+ 401 676
= 17723 17445
refl 17722
law 17725
subst 17724 55 1 14253 17726
spec 13852 1 17420
subst 17721 17722 17241 17727 17728
= 17042 64
refl 17673
law 17731
subst 17730 193 530 16289 17732
subst 17718 17719 17241 17729 17733
refl 17674
law 17735
subst 17717 17673 17241 17734 17736
subst 17678 17699 17679 17716 17737
subst 17678 17679 17511 17698 17738
refl 17675
law 17740
subst 17677 17674 17511 17739 17741
* 1 17043
= 17044 17743
s 193
= 17041 1
+ 530 51
+ 13849 51
= 17748 1
+ 51 16273
+ 51 16245
= 17751 530
refl 17750
law 17753
subst 17752 16273 530 16275 17754
spec 15683 51 16269
subst 17749 17750 17510 17755 17756
s 530
= 1 17748
+ 530 0
s 17760
+ 13849 0
s 17762
= 17763 193
add0 530
law 17765
refl 17761
law 17767
subst 17764 17760 530 17766 17768
addS 530 0
law 17770
subst 17749 17761 17758 17769 17771
refl 17747
law 17773
subst 17759 17747 17758 17772 17774
= 17041 193
refl 17745
law 17777
subst 17776 193 530 16289 17778
subst 17746 17758 17747 17775 17779
subst 17746 17747 17510 17757 17780
* 17745 17674
refl 17782
law 17783
subst 17744 17745 17510 17781 17784
subst 17045 17675 17512 17742 17785
subst 17045 17512 17053 17672 17786
subst 17045 17053 17056 17509 17787
subst 17039 193 5 17040 17788
mp 17032 17033 17789
intro 17790
mp 17029 2138 17791
intro 17792
gen 17793
mp 196 17022 17794
intro 17795
dne 17796
intro 17797
gen 17798
mp 684 17020 17799
intro 17800
spec 198 1 2138
spec 9036 1 9037
mp 620 17803 2138
mp 9034 17804 9492
intro 17805
mp 192 17802 17806
intro 17807
gen 17808
mp 675 17801 17809
intro 17810
= 8 239
imp 17812 89
all 17813
imp 17814 89
imp 17815 659
imp 620 17816
all 17817
imp 17818 663
imp 17819 89
imp 17820 89
imp 620 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 671 17826
all 17827
= 8 0
imp 17829 89
all 17830
imp 17831 89
imp 17832 659
imp 620 17833
all 17834
imp 17835 200
imp 17836 89
imp 17837 89
imp 620 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
ind 671
= 59 168
imp 17845 89
all 17846
imp 17847 89
imp 17832 17848
imp 620 17849
all 17850
imp 102 89
imp 17851 17852
imp 17853 89
imp 17854 89
imp 534 17855
imp 17856 89
spec 17841 193 2138
mp 534 2138 16214
= 530 0
imp 17860 89
all 17861
imp 17862 89
spec 181 0 2138
imp 108 620
imp 616 17865
all 17866
spec 125 51 2138
spec 17867 1 17868
spec 17866 0 17869
mp 620 17870 2138
mp 17832 17871 2138
mp 17863 17864 17872
intro 17873
dne 17874
intro 17875
intro 17876
gen 17877
mp 17851 2138 17878
mp 102 17879 12307
intro 17880
mp 17854 17859 17881
intro 17882
mp 17857 17858 17883
intro 17884
mp 17843 17844 17885
= 8 255
imp 17887 89
all 17888
imp 17889 89
imp 17890 659
imp 620 17891
all 17892
imp 924 89
imp 17893 17894
imp 17895 89
imp 17896 89
imp 620 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
* 5 168
= 530 17903
imp 17904 89
all 17905
imp 17906 89
* 17 239
= 59 17908
imp 17909 89
all 17910
imp 17911 89
imp 17815 17912
imp 620 17913
all 17914
= 113 17903
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
imp 17915 17920
imp 17921 89
imp 17922 89
imp 17907 17923
imp 17924 89
spec 17900 17487 2138
= 530 168
imp 17927 89
all 17928
imp 17929 89
spec 627 1 2138
spec 626 6 17931
mp 620 17932 2138
spec 534 5 2138
mp 17930 17933 17934
mp 17907 2138 17935
= 1 168
imp 17937 89
= 70 112
imp 17939 89
all 17940
imp 17941 89
= 70 148
imp 17943 89
all 17944
imp 17945 89
imp 17942 17946
spec 640 1 2138
spec 639 5 17948
spec 17947 168 17949
imp 700 743
imp 620 17951
spec 17952 1 2138
mp 620 17953 2138
spec 642 17 5264
spec 209 168 5262
mp 17815 17956 2138
mp 17938 17957 2138
mp 539 17955 17958
mp 655 17954 17959
mp 659 17950 17960
mp 17912 2138 17961
intro 17962
= 64 17903
spec 17910 5 2138
= 15637 17908
subst 4744 1 168 2138 4842
* 1 239
= 540 17968
spec 66 168 2138
spec 17969 5 17970
subst 17966 168 1 17967 17971
mp 17964 17965 17972
intro 17973
mp 17912 2138 17974
intro 17975
mp 17938 17963 17976
intro 17977
dne 17978
intro 17979
intro 17980
gen 17981
mp 17915 2138 17982
= 8 17903
imp 17984 89
all 17985
imp 17986 89
spec 2752 1 2753
spec 13173 17487 17988
mp 121 17989 2138
spec 650 1 2138
spec 649 6 17991
mp 17930 17992 17934
mp 17987 17990 17993
mp 17919 17983 17994
intro 17995
mp 17922 17936 17996
intro 17997
mp 17925 17926 17998
intro 17999
intro 18000
mp 121 2138 2138
intro 18002
intro 18003
mp 664 2138 18004
intro 18005
dne 18006
mp 121 18001 18007
intro 18008
mp 662 2138 2138
intro 18010
intro 18011
mp 664 2138 18012
intro 18013
dne 18014
mp 662 18009 18015
intro 18016
mp 665 2138 2138
intro 18018
intro 18019
mp 667 2138 18020
intro 18021
dne 18022
mp 665 18017 18023
intro 18024
mp 667 2138 11689
intro 18026
dne 18027
mp 620 18025 18028
intro 18029
mp 668 18030 2138
mp 17902 2138 18031
intro 18032
gen 18033
mp 670 2138 18034
intro 18035
dne 18036
intro 18037
gen 18038
mp 17828 17886 18039
gen 18040
mp 673 17811 18041
intro 18042
+ 13684 1
= 18044 69
imp 18045 89
all 18046
imp 18047 89
= 25 13684
imp 18049 89
all 18050
imp 18051 89
= 113 14536
imp 18053 89
all 18054
imp 18055 89
+ 14536 1
= 18057 5
imp 18058 89
all 18059
imp 18060 89
imp 18061 121
imp 18056 18062
spec 13174 13681 13175
spec 18063 59 18064
= 5 13681
imp 2769 121
spec 110 5 2138
spec 18067 13681 18068
= 1 13684
refl 13681
law 18071
subst 18070 13681 5 13707 18072
mp 18066 18069 18073
mp 18052 18065 18074
= 18057 148
imp 18076 89
all 18077
imp 18078 89
imp 620 18079
imp 15349 18080
= 147 14547
imp 18082 89
all 18083
imp 18084 89
imp 108 18085
imp 13222 18086
all 18087
= 2741 112
imp 18089 89
all 18090
imp 18091 89
* 229 17
+ 18093 1
= 18094 148
imp 18095 89
all 18096
imp 18097 89
imp 108 18098
imp 18092 18099
all 18100
all 18101
spec 157 5 2138
spec 18102 5 18103
spec 18088 51 18104
spec 18081 1 18105
mp 11720 18106 11722
mp 620 18107 2138
mp 18048 18075 18108
intro 18109
gen 18110
gen 18111
mp 651 18043 18112
intro 18113
+ 16247 1
= 18115 16245
imp 18116 89
all 18117
imp 18118 89
= 14414 18
imp 18120 89
all 18121
imp 18122 89
imp 18123 13171
all 18124
spec 166 5 2138
spec 18125 1 18126
spec 164 51 18127
= 169 16245
imp 18129 89
all 18130
imp 18131 89
= 18115 168
imp 18133 89
all 18134
imp 18135 89
+ 14699 1
= 18137 239
imp 18138 89
all 18139
imp 18140 89
= 18137 5
imp 18142 89
all 18143
imp 18144 89
imp 4727 18145
imp 18141 18146
+ 13862 1
= 18148 17
imp 18149 89
all 18150
imp 18151 89
= 18148 5
imp 18153 89
all 18154
imp 18155 89
imp 108 18156
imp 18152 18157
all 18158
spec 125 16245 2138
spec 18159 6 18160
spec 18147 16273 18161
= 16245 6
imp 16249 18145
spec 110 16245 2138
spec 18164 6 18165
refl 6
law 18167
subst 17937 6 13849 16262 18168
subst 16249 13849 6 18169 16246
mp 18163 18166 18170
mp 18136 18162 18171
= 7 16245
imp 18173 89
all 18174
imp 18175 89
= 349 168
imp 18177 89
all 18178
imp 18179 89
imp 186 4727
imp 18180 18181
spec 11775 193 11776
spec 18182 16273 18183
mp 173 18184 2138
= 193 16273
imp 16272 186
spec 110 193 2138
spec 18187 16273 18188
subst 16276 16273 530 16275 16287
subst 16272 530 16273 18190 16289
mp 18186 18189 18191
mp 18176 18185 18192
mp 18132 18172 18193
mp 18119 18128 18194
intro 18195
gen 18196
gen 18197
mp 644 18114 18198
intro 18199
= 14194 685
imp 18201 89
all 18202
imp 18203 89
* 112 64
= 18205 69
spec 18202 64 2138
* 127 14346
= 18208 1
* 629 5
* 14547 17
= 18211 15637
refl 18210
law 18213
subst 18212 629 17 2138 18214
= 1 18211
spec 15055 1 15056
spec 14582 5 18217
subst 18216 18210 18205 18218 18214
subst 18209 18210 69 18215 18219
mp 18206 18207 18220
intro 18221
mp 18204 2138 18222
intro 18223
gen 18224
mp 632 2138 18225
intro 18226
dne 18227
intro 18228
gen 18229
gen 18230
gen 18231
mp 641 18200 18232
intro 18233
+ 15809 1
= 18235 69
imp 18236 89
all 18237
imp 18238 89
= 530 15809
imp 18240 89
all 18241
imp 18242 89
= 18235 5
imp 18244 89
all 18245
imp 18246 89
imp 18247 620
imp 18243 18248
spec 17867 15809 17868
spec 18249 59 18250
= 51 15809
= 51 1
imp 18253 620
spec 110 51 2138
spec 18254 15809 18255
= 1 15809
refl 15809
law 18258
subst 18257 15809 51 15824 18259
mp 18252 18256 18260
mp 18243 18251 18261
= 18235 148
imp 18263 89
all 18264
imp 18265 89
imp 620 18266
imp 801 18267
= 13241 14547
imp 18269 89
all 18270
imp 18271 89
imp 108 18272
imp 696 18273
all 18274
spec 13256 5 13257
spec 18275 51 18276
spec 18268 1 18277
mp 616 18278 2138
mp 620 18279 2138
mp 18239 18262 18280
intro 18281
intro 18282
gen 18283
gen 18284
mp 628 18234 18285
intro 18286
imp 238 89
all 18288
imp 387 89
all 18290
imp 18291 89
= 263 570
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 559 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
all 18302
spec 587 112 2138
spec 18303 17 18304
spec 18292 1 18305
imp 9876 89
imp 10726 89
all 18308
imp 834 89
all 18310
imp 18311 89
imp 12420 89
all 18313
imp 18314 89
all 18315
spec 587 127 2138
spec 18316 112 18317
spec 18312 17 18318
imp 1497 89
all 18320
imp 18321 89
imp 119 652
imp 18323 89
all 18324
imp 18325 89
spec 593 5 2138
spec 18326 1 18327
imp 6080 89
all 18329
imp 18330 89
spec 18329 1 2138
= 864 1086
imp 18333 89
all 18334
imp 18335 89
+ 1091 127
= 449 18337
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
imp 18336 18342
imp 18343 89
imp 9407 89
= 13 112
imp 18345 18346
imp 18347 89
imp 1115 18348
imp 18349 89
imp 18350 89
imp 18344 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
spec 1495 17 2138
= 349 258
imp 18358 89
all 18359
imp 18360 89
+ 264 112
= 263 18362
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
imp 18361 18367
imp 18368 89
imp 10619 590
imp 18370 89
imp 18371 89
imp 18369 18372
imp 18373 89
spec 18354 5 2138
mp 18369 2138 2138
mp 10619 2138 2138
mp 589 18377 2138
intro 18378
mp 18371 18376 18379
intro 18380
mp 18374 18375 18381
intro 18382
mp 18356 18357 18383
intro 18384
mp 1497 18332 18385
intro 18386
mp 18331 2138 18387
intro 18388
gen 18389
mp 591 18328 18390
intro 18391
dne 18392
mp 18322 2138 18393
intro 18394
gen 18395
mp 18309 18319 18396
intro 18397
dne 18398
mp 18307 2138 18399
intro 18400
gen 18401
mp 18289 18306 18402
intro 18403
dne 18404
gen 18405
gen 18406
gen 18407
gen 18408
mp 612 18287 18409
intro 18410
imp 663 655
spec 206 5 2138
spec 18412 1 18413
mp 200 18414 2138
imp 1531 89
all 18416
imp 18417 89
spec 18416 1 2138
intro 2138
mp 589 18419 18420
intro 18421
mp 18418 2138 18422
intro 18423
gen 18424
mp 203 18415 18425
intro 18426
dne 18427
mp 592 2138 18428
intro 18429
mp 105 2138 2138
intro 18431
dne 18432
intro 18433
mp 589 18419 18434
intro 18435
mp 18418 2138 18436
intro 18437
gen 18438
mp 107 2138 18439
intro 18440
dne 18441
mp 592 2138 18442
intro 18443
mp 200 18430 18444
intro 18445
dne 18446
gen 18447
gen 18448
mp 594 18411 18449
intro 18450
imp 568 89
all 18452
= 12325 17
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
imp 245 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
* 193 5
spec 552 18464 2138
spec 18463 17 18465
imp 254 89
all 18467
imp 18468 89
spec 18467 1 2138
imp 12332 254
* 374 1
+ 18472 5
= 18473 256
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 378 18478
imp 18479 89
imp 18480 387
all 18481
= 561 263
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
imp 559 18487
imp 18488 89
imp 18489 18299
all 18490
all 18491
spec 581 112 2138
spec 18492 17 18493
spec 18482 5 18494
spec 18471 1 18495
mp 568 18496 2138
mp 577 18470 18497
intro 18498
mp 18469 2138 18499
intro 18500
gen 18501
mp 18453 18466 18502
intro 18503
dne 18504
gen 18505
gen 18506
gen 18507
mp 588 18451 18508
intro 18509
mp 567 2138 12451
intro 18511
dne 18512
mp 559 2138 18513
mp 565 2138 2138
intro 18515
intro 18516
mp 567 2138 18517
intro 18518
dne 18519
spec 426 1 2138
= 1 12464
subst 18522 561 127 2138 12472
subst 7968 561 570 12473 18523
mp 571 18521 18524
intro 18525
mp 428 2138 18526
intro 18527
gen 18528
mp 564 18520 18529
intro 18530
dne 18531
mp 574 18514 18532
intro 18533
intro 18534
gen 18535
gen 18536
gen 18537
gen 18538
mp 582 18510 18539
intro 18540
= 541 168
imp 18542 89
all 18543
imp 18544 89
imp 18545 89
imp 539 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 551 18551
all 18552
= 7 168
imp 18554 89
all 18555
imp 18556 89
+ 17023 5
= 18558 0
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
imp 18557 18563
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
ind 551
+ 58 0
= 18570 0
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
imp 534 18575
imp 18576 89
spec 18566 0 2138
* 193 0
+ 18579 0
= 18580 0
spec 18572 0 2138
* 6 0
+ 18583 0
= 18584 1
mul0 193
law 18586
add0 18579
law 18588
subst 18585 18579 0 18587 18589
mp 18581 18582 18590
intro 18591
mp 18574 17859 18592
intro 18593
mp 18577 18578 18594
intro 18595
mp 18568 18569 18596
+ 872 5
= 18598 239
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
imp 5193 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
mp 545 2138 2138
intro 18609
intro 18610
mp 547 2138 18611
intro 18612
dne 18613
+ 12507 5
= 18615 255
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
imp 1354 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
= 6 239
imp 18626 89
s 168
+ 18628 1
= 18629 255
imp 18630 89
all 18631
imp 18632 89
+ 872 168
= 18634 239
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
imp 18633 18639
imp 18640 89
spec 18623 6 2138
imp 16244 89
= 10742 5
imp 18644 89
all 18645
imp 18646 89
imp 18643 18647
imp 4727 18648
spec 210 6 2138
spec 18649 239 18650
mp 11728 18651 2138
mp 18627 18652 2138
mp 18633 2138 18653
+ 540 6
= 18655 168
spec 18636 1 2138
+ 869 168
= 18658 1
s 541
s 12494
= 18661 193
refl 18660
law 18663
subst 18662 541 17 2138 18664
addS 540 5
law 18666
subst 18659 18660 168 18665 18667
mp 18656 18657 18668
intro 18669
mp 18638 18654 18670
intro 18671
mp 18641 18642 18672
intro 18673
mp 18625 2138 18674
intro 18675
+ 872 0
= 18677 239
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
imp 13230 18682
imp 18683 89
spec 18623 0 2138
spec 534 112 2138
mp 13230 2138 18686
* 239 193
+ 18688 0
= 18689 168
spec 18679 193 2138
+ 12931 0
= 18692 1
+ 540 239
= 12775 1
+ 64 1
+ 64 168
= 18696 18697
= 1 255
subst 17937 6 239 2138 18168
refl 239
law 18701
subst 18699 239 6 18700 18702
+ 58 6
refl 18704
law 18705
subst 18698 6 239 18703 18706
subst 18695 18655 168 18668 18707
mulS 239 1
law 18709
add0 18688
law 18711
subst 18693 18688 18694 18710 18712
subst 18693 18694 168 18708 18713
mp 18690 18691 18714
intro 18715
mp 18681 18687 18716
intro 18717
mp 18684 18685 18718
intro 18719
mp 18625 2138 18720
intro 18721
mp 18627 18676 18722
intro 18723
dne 18724
mp 18625 2138 18725
intro 18726
gen 18727
mp 544 18614 18728
intro 18729
dne 18730
intro 18731
mp 547 2138 12665
intro 18733
dne 18734
mp 539 18732 18735
mp 18608 2138 18736
intro 18737
gen 18738
mp 550 2138 18739
intro 18740
dne 18741
intro 18742
gen 18743
mp 18553 18597 18744
gen 18745
mp 553 18541 18746
intro 18747
imp 97 534
spec 175 0 2138
spec 18749 1 18750
mp 97 18751 4735
gen 18752
mp 535 18748 18753
intro 18754
= 51 408
imp 18756 89
all 18757
imp 18758 89
imp 18759 89
imp 406 18760
imp 18761 89
= 51 424
imp 18763 89
all 18764
imp 18765 89
imp 18766 89
imp 423 18767
imp 18768 89
imp 3625 1489
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
= 51 493
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
imp 491 18782
imp 18783 89
imp 18784 89
imp 18777 18785
imp 18786 89
imp 18787 89
imp 18769 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
all 18794
imp 18795 89
imp 419 18796
all 18797
imp 18798 89
imp 18762 18799
imp 18800 89
imp 18801 89
imp 18762 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
spec 524 51 2138
s 15809
= 400 18809
imp 18810 89
all 18811
imp 18812 89
* 1 18809
+ 18814 51
= 51 18815
imp 18816 89
all 18817
imp 18818 89
imp 18819 89
imp 18813 18820
imp 18821 89
* 239 51
s 18823
= 169 18824
imp 18825 89
all 18826
imp 18827 89
* 1 18824
+ 18829 17
= 51 18830
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
imp 18828 18835
imp 18836 89
* 485 51
s 18838
= 484 18839
imp 18840 89
all 18841
imp 18842 89
* 1 18839
+ 18844 69
= 51 18845
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 18843 18850
imp 18851 89
imp 18852 89
imp 1126 18853
imp 18854 89
imp 18855 89
imp 18837 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 419 18864
all 18865
imp 18866 89
imp 18822 18867
imp 18868 89
imp 18869 89
imp 18822 18870
imp 18871 89
spec 18805 51 2138
= 399 18809
= 399 1
= 400 5
imp 18876 89
all 18877
imp 18878 89
imp 18875 18879
spec 110 399 2138
spec 18880 18809 18881
+ 51 51
= 1 18809
= 18809 1
= 1 18883
= 18883 1
+ 51 0
s 18888
= 18889 193
add0 51
law 18891
refl 18889
law 18893
subst 18890 18888 51 18892 18894
addS 51 0
law 18896
subst 18887 18889 399 18895 18897
refl 18883
law 18899
subst 18886 18883 399 18898 18900
= 18809 193
refl 18809
law 18903
subst 18902 15809 51 15824 18904
subst 18885 399 18883 18901 18905
subst 18884 18809 18883 18906 18904
subst 18875 18883 18809 18907 18901
mp 18874 18882 18908
mp 18813 2138 18909
* 0 18809
+ 18911 51
= 51 18912
spec 18817 0 2138
= 1 18912
= 18912 1
+ 0 51
spec 3 51 2138
= 18912 16273
= 18911 1
* 0 18883
spec 49 18883 2138
= 18911 48
refl 18911
law 18924
subst 18923 18809 18883 18906 18925
subst 18920 18921 0 18922 18926
refl 18912
law 18928
subst 18919 18911 0 18927 18929
subst 18916 18917 51 18918 18930
subst 18915 18912 51 18931 18929
mp 18913 18914 18932
intro 18933
mp 18819 18910 18934
intro 18935
mp 18822 2138 18936
mp 18866 18937 4741
intro 18938
mp 18869 18937 18939
intro 18940
mp 18872 18873 18941
intro 18942
mp 18807 18808 18943
intro 18944
gen 18945
gen 18946
gen 18947
mp 529 18755 18948
intro 18949
imp 37 89
imp 117 89
imp 2610 295
imp 18953 89
imp 18954 89
imp 2073 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 3625 2171
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 1175 18972
imp 4727 18973
spec 3458 5 2138
spec 18974 17 18975
imp 17894 1994
spec 221 17 2138
spec 18977 5 18978
mp 18952 18979 2138
mp 15345 18976 18980
mp 353 18981 2138
= 7 258
imp 18983 89
all 18984
imp 18985 89
+ 264 5
= 263 18987
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
imp 18986 18992
imp 18993 89
imp 2648 295
imp 18995 89
imp 18996 89
imp 3625 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 18994 19005
imp 332 19006
= 7 6059
imp 19008 89
all 19009
imp 19010 89
+ 6064 5
= 439 19012
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
imp 19011 19017
imp 19018 89
imp 19019 295
imp 19020 89
imp 19021 89
imp 2374 19022
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
imp 2610 19030
imp 978 19031
all 19032
* 255 439
s 19034
= 169 19035
imp 19036 89
all 19037
imp 19038 89
* 1 19035
+ 19040 17
= 1032 19041
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 19039 19046
imp 19047 89
= 7 1263
imp 19049 89
all 19050
imp 19051 89
+ 1268 5
= 1032 19053
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
imp 19052 19058
imp 19059 89
imp 19060 295
imp 19061 89
imp 19062 89
imp 19048 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 2168 19071
imp 2663 19072
all 19073
all 19074
= 439 231
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
imp 228 19080
imp 19081 89
= 439 247
imp 19083 89
all 19084
imp 19085 89
imp 19086 89
imp 245 19087
imp 19088 89
= 1015 265
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
imp 262 19094
imp 19095 89
= 1015 281
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 279 19101
imp 19102 89
imp 19103 295
imp 19104 89
imp 19105 89
imp 19096 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 19111 89
all 19112
imp 19113 89
imp 19089 19114
imp 19082 19115
all 19116
all 19117
all 19118
spec 312 229 2138
spec 19119 127 19120
spec 19075 17 19121
spec 19033 5 19122
spec 19007 1 19123
mp 387 19124 2138
mp 372 19125 2138
mp 18963 18982 19126
intro 19127
dne 19128
mp 37 2138 19129
intro 19130
imp 1099 3077
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 1470 2171
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
imp 1175 19148
imp 2738 19149
spec 3458 17 2138
spec 19150 5 19151
imp 7251 89
imp 19153 2738
imp 924 19154
spec 210 17 2138
spec 19155 5 19156
mp 117 19157 2138
mp 18951 19158 2138
mp 3653 19152 19159
mp 357 19160 2138
imp 1470 3174
imp 19162 89
imp 19163 89
all 19164
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 332 19169
imp 18994 19170
imp 2374 3272
imp 19172 89
imp 19173 89
all 19174
imp 19175 89
imp 19176 89
all 19177
imp 19178 89
imp 2622 19179
imp 978 19180
all 19181
spec 19075 5 19121
spec 19182 17 19183
spec 19171 1 19184
mp 372 19185 2138
mp 387 19186 2138
mp 19139 19161 19187
intro 19188
dne 19189
mp 37 2138 19190
intro 19191
mp 18952 19131 19192
intro 19193
dne 19194
mp 37 2138 19195
intro 19196
mp 37 2138 2138
intro 19198
mp 18951 19197 19199
intro 19200
dne 19201
intro 19202
intro 19203
intro 19204
intro 19205
gen 19206
gen 19207
gen 19208
intro 19209
gen 19210
gen 19211
gen 19212
mp 398 18950 19213
intro 19214
imp 10726 295
imp 19216 89
imp 19217 89
imp 10874 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
spec 304 1 2138
= 292 1
imp 19225 89
imp 19226 19225
imp 19227 89
imp 254 19228
imp 19229 89
imp 19230 89
imp 238 19231
imp 19232 89
spec 19221 1 2138
mp 238 2138 2138
mp 254 2138 2138
intro 2848
mp 19227 19236 19237
intro 19238
mp 19230 19235 19239
intro 19240
mp 19233 19234 19241
intro 19242
mp 19223 19224 19243
intro 19244
intro 19245
intro 19246
gen 19247
gen 19248
gen 19249
gen 19250
gen 19251
mp 313 19215 19252
intro 19253
imp 4744 89
spec 209 5 5262
mp 204 19256 18415
spec 18067 1 18068
subst 4744 1 5 2138 4842
mp 104 19258 19259
mp 108 2138 19260
intro 19261
mp 19255 19257 19262
intro 19263
gen 19264
gen 19265
mp 222 19254 19266
intro 19267
spec 11775 1 11776
spec 4729 5 19269
spec 12127 1 12128
mp 108 19271 2138
mp 187 19272 2138
mp 186 19270 19273
mp 204 19274 2138
mp 11761 11762 19275
intro 19276
dne 19277
intro 19278
intro 19279
gen 19280
gen 19281
mp 215 19268 19282
intro 19283
mp 192 17802 2138
spec 2561 1 2138
+ 255 5
= 19287 1
= 1 133
refl 135
law 19290
subst 19289 135 17 2138 19291
subst 5707 17 135 19292 5709
= 19287 128
+ 51 1541
+ 112 193
+ 127 6
= 1 19297
= 19297 1
+ 112 530
+ 127 13849
= 19301 1
+ 51 113
+ 51 9116
= 19304 530
spec 14087 1 14088
refl 19303
law 19307
subst 19305 113 1541 19306 19308
+ 127 530
+ 51 128
= 19310 19311
spec 14099 51 14100
spec 19312 1 19313
subst 19302 19303 19295 19309 19314
= 19297 128
refl 19296
law 19317
subst 19316 193 530 16289 19318
subst 19299 19300 19295 19315 19319
subst 19298 19296 19295 19320 19318
+ 14491 1
+ 13830 5
= 19323 1
+ 13830 1
= 19325 19311
spec 15684 112 15685
spec 19326 1 19327
subst 19324 19303 19295 19309 19328
= 19287 13
refl 349
law 19331
subst 19330 239 14491 14717 19332
subst 19288 19322 19295 19329 19333
subst 19288 19295 19296 19321 19334
subst 19294 193 5 17040 19335
subst 19288 135 17 19293 19336
mp 3650 19286 19337
intro 19338
mp 2563 2138 19339
intro 19340
gen 19341
mp 196 19285 19342
intro 19343
dne 19344
mp 3653 2138 19345
intro 19346
= 112 113
= 1 14703
refl 2764
law 19350
subst 19349 2764 17 16658 19351
subst 19348 0 1 9492 19352
subst 7251 25 5 2138 19353
mp 37 2138 19354
intro 19355
dne 19356
mp 3653 2138 19357
intro 19358
mp 192 19347 19359
intro 19360
dne 19361
mp 3653 2138 19362
intro 19363
gen 19364
mp 107 2138 19365
intro 19366
dne 19367
intro 19368
intro 19369
gen 19370
gen 19371
mp 211 19284 19372
intro 19373
imp 186 89
= 8 168
imp 19376 89
all 19377
imp 19378 89
imp 19375 19379
all 19380
imp 206 19381
all 19382
imp 97 89
imp 19384 17832
all 19385
ind 206
mp 97 2138 4735
intro 19388
dne 19389
intro 19390
gen 19391
mp 19386 19387 19392
= 25 239
imp 19394 89
all 19395
imp 19396 89
spec 175 1 2138
spec 174 17 19398
imp 17894 700
spec 19400 1 2138
= 864 6
imp 19402 89
all 19403
imp 19404 89
imp 924 19405
spec 175 17 2138
spec 19406 1 19407
mp 121 19408 2138
subst 2738 193 5 17040 19409
mp 3653 2138 19410
intro 19411
mp 663 19401 19412
mp 655 19399 19413
subst 17890 193 5 17040 19414
mp 19397 2138 19415
intro 19416
gen 19417
mp 196 19285 19418
intro 19419
dne 19420
mp 19379 2138 19421
intro 19422
spec 97 6 2138
subst 17815 0 1 9492 19424
mp 19379 2138 19425
intro 19426
mp 192 19423 19427
intro 19428
dne 19429
intro 19430
gen 19431
intro 19432
gen 19433
mp 19383 19393 19434
mp 207 19374 19435
intro 19436
= 193 0
imp 19438 89
= 6 193
imp 19440 89
all 19441
imp 19442 89
imp 19439 19443
imp 198 19444
all 19445
= 0 193
imp 19447 89
all 19448
imp 19449 89
imp 3089 19450
ind 198
mp 3074 2138 3467
intro 19453
dne 19454
intro 19455
mp 19451 19452 19456
= 193 193
spec 19441 1 2138
refl 193
law 19460
mp 19458 19459 19461
intro 19462
intro 19463
intro 19464
gen 19465
mp 19446 19457 19466
mp 199 19437 19467
intro 19468
mp 186 19270 2138
spec 110 1 2138
spec 109 5 19471
mp 4744 19472 2871
mp 204 19470 19473
mp 11761 11762 19474
intro 19475
intro 19476
gen 19477
gen 19478
mp 190 19469 19479
intro 19480
nz 1
law 19482
+ 5 193
= 19484 289
+ 1 6
= 19486 292
= 6 0
imp 19487 19488
+ 1 168
= 19490 13
= 168 5
imp 19491 19492
all 19493
spec 46 193 2138
spec 19494 0 19495
spec 19489 5 19496
+ 17 6
= 19498 1
subst 16228 5 289 2862 2138
+ 17 13849
= 19501 1
+ 17 530
= 19503 16238
spec 13940 51 13941
spec 19504 1 19505
subst 19502 15182 16225 16236 19506
= 19498 25
refl 19484
law 19509
subst 19508 193 530 16289 19510
subst 19499 15181 16225 19507 19511
subst 19499 16225 7 16267 19512
subst 19499 7 289 19500 19513
mp 19485 19497 19514
mp 19438 19483 19515
mp 89 2138 19516
intro 19517
gen 19518
mp 179 2138 19519
intro 19520
dne 19521
intro 19522
gen 19523
mp 182 19481 19524
intro 19525
spec 18178 1 2138
+ 239 5
= 19528 193
subst 9395 25 5 2138 9397
subst 2763 5 25 19530 2785
= 19528 1
+ 51 42
s 25
s 135
= 1 19535
= 19535 1
+ 42 51
+ 1538 51
= 19539 1
+ 1 16229
spec 15183 17 15185
+ 1 16247
+ 5 14699
= 19544 8
refl 19543
law 19546
subst 19545 16247 16229 16653 19547
+ 1538 1
= 19549 13938
spec 22 17 13631
spec 19550 51 19551
subst 19540 19543 19541 19548 19552
subst 19540 19541 19533 19542 19553
s 42
= 1 19539
+ 42 0
s 19557
+ 1538 0
s 19559
= 19560 193
add0 42
law 19562
refl 19558
law 19564
subst 19561 19557 42 19563 19565
addS 42 0
law 19567
subst 19540 19558 19555 19566 19568
refl 19538
law 19570
subst 19556 19538 19555 19569 19571
= 19535 193
spec 11534 1 11535
refl 19534
law 19575
subst 19573 25 42 19574 19576
subst 19537 19555 19538 19572 19577
subst 19537 19538 19533 19554 19578
subst 19536 19534 19533 19579 19576
+ 14491 5
= 19581 1
+ 51 135
= 19583 530
refl 16238
law 19585
subst 19584 25 42 19574 19586
= 19322 19303
spec 15684 17 15685
spec 19588 1 19589
subst 19582 16238 19533 19587 19590
= 19528 13
refl 169
law 19593
subst 19592 168 16229 16668 19594
subst 19532 16237 19533 19591 19595
subst 19532 19533 19534 19580 19596
subst 19529 25 5 19531 19597
mp 170 19527 19598
intro 19599
mp 18180 2138 19600
intro 19601
gen 19602
mp 107 2138 19603
intro 19604
dne 19605
intro 19606
gen 19607
gen 19608
mp 176 19526 19609
intro 19610
+ 113 5
= 19612 18
= 14414 113
= 9116 112
imp 19614 19615
= 11239 8
= 11238 5
imp 19617 19618
all 19619
spec 40 113 2138
spec 19620 17 19621
spec 19616 5 19622
+ 9116 17
= 19624 1
+ 1 1538
+ 133 5
= 1 19627
= 19627 1
+ 9095 5
= 19630 1
+ 5 1541
spec 32 112 13956
+ 17 9116
= 19634 25
refl 13938
law 19636
subst 19635 113 1541 19306 19637
+ 9095 1
+ 17 128
= 19639 19640
spec 13588 112 13589
spec 19641 1 19642
subst 19631 13938 19632 19638 19643
subst 19631 19632 19626 19633 19644
= 19627 13
spec 14087 5 14088
refl 159
law 19648
subst 19646 135 1538 19647 19649
subst 19629 19549 19626 19645 19650
subst 19628 159 19626 19651 19649
+ 1541 5
+ 7215 17
= 19654 1
+ 1 135
+ 5 133
= 19657 8
refl 19656
law 19659
subst 19658 135 1538 19647 19660
+ 7215 1
= 19662 14108
spec 22 112 13631
spec 19663 5 19664
subst 19655 19656 19626 19661 19665
= 19624 42
refl 19612
law 19668
subst 19667 113 1541 19306 19669
subst 19625 19653 19626 19666 19670
subst 19625 19626 159 19652 19671
subst 19625 159 18 2138 19672
mp 19613 19623 19673
mp 114 9426 19674
intro 19675
mp 132 2138 19676
intro 19677
gen 19678
mp 162 2138 19679
intro 19680
dne 19681
intro 19682
gen 19683
gen 19684
gen 19685
mp 167 19611 19686
intro 19687
+ 9964 1
= 19689 146
imp 19690 89
all 19691
imp 19692 89
* 256 127
+ 19694 1
= 19695 9964
imp 19696 89
all 19697
imp 19698 89
+ 14322 14194
+ 9964 19700
= 19701 146
spec 19697 19700 2138
+ 14347 64
+ 19694 19704
= 19705 7074
= 1 13472
refl 783
law 19708
subst 19707 783 127 2138 19709
subst 7070 127 783 19710 7072
* 13472 5
+ 14347 19712
+ 19694 19713
* 13472 1
= 19714 19715
subst 5707 17 113 9447 5709
= 19714 1
+ 14322 14462
+ 13512 19719
+ 64 19720
* 783 113
* 13472 9116
= 1 19723
= 19723 1
* 7233 1541
+ 17 256
* 19727 7215
= 19728 1
+ 64 14322
+ 13512 14462
+ 19730 19731
+ 14346 14347
* 127 256
+ 13531 19734
+ 19733 19735
= 19736 1
+ 14322 19731
+ 64 19738
+ 14347 19735
+ 14346 19740
= 19741 14365
+ 14347 13558
+ 13531 15669
= 19743 19744
spec 16712 13512 16713
spec 19745 14462 19746
refl 19739
law 19748
subst 19742 19738 19720 19747 19749
+ 19733 1
+ 14346 15669
= 19751 19752
spec 14482 14322 14483
spec 19753 19731 19754
subst 19737 19739 19721 19750 19755
* 5 1541
* 229 1541
+ 19757 19758
* 17 7215
* 256 7215
+ 19760 19761
= 19762 1
+ 19730 19758
+ 19733 19761
= 19765 19751
= 19761 1
+ 13846 9964
+ 14167 19694
= 19769 1
+ 13512 9964
+ 13531 19694
= 19772 13558
spec 14174 112 14175
refl 19771
law 19775
subst 19773 9964 14462 19774 19776
+ 1 19694
= 19769 19778
refl 19768
law 19780
subst 19779 13846 13512 14176 19781
subst 19770 19771 19731 19777 19782
* 256 8
+ 14167 14173
= 19784 19785
* 263 8
* 263 5
+ 19788 16856
= 19787 19789
all 19790
spec 74 229 2138
spec 19791 1 19792
spec 19786 112 19793
subst 19767 19768 19731 19783 19794
refl 19764
law 19796
subst 19766 19758 19731 19795 19797
+ 1 19761
= 19762 19799
= 19760 1
+ 59 14322
+ 69 14347
= 19803 16532
refl 19802
law 19805
subst 19804 59 64 15729 19806
spec 13698 1 13699
spec 72 112 19808
subst 19801 19802 19730 19807 19809
refl 19759
law 19811
subst 19800 19757 19730 19810 19812
subst 19763 19764 19732 19798 19813
* 19727 1
+ 70 14173
= 19815 19816
* 135 1
+ 629 59
= 19818 19819
all 19820
spec 80 5 2138
spec 19821 229 19822
spec 19817 1541 19823
subst 19729 19759 19732 19814 19824
subst 19729 19732 19721 19756 19825
* 7233 113
* 19727 9116
= 19828 19815
refl 19827
law 19830
subst 19829 113 1541 19306 19831
* 1 9116
= 19723 19833
spec 13792 5 13793
refl 19722
law 19836
subst 19834 783 7233 19835 19837
subst 19725 19827 19726 19832 19838
subst 19725 19726 19721 19826 19839
subst 19724 19722 19721 19840 19837
+ 13512 14322
+ 64 19842
+ 14462 19843
+ 13531 14347
+ 14346 19845
+ 19734 19846
= 19847 1
+ 14462 19842
+ 64 19849
+ 19734 19845
+ 14346 19851
= 19852 14365
= 19851 1
+ 14462 14322
+ 13512 19855
+ 19734 14347
+ 13531 19857
= 19858 13558
+ 19734 1
+ 1 19734
= 19860 19861
spec 15 14462 2138
spec 19862 14322 19863
refl 19856
law 19865
subst 19859 19855 19719 19864 19866
+ 19734 13558
+ 13531 19860
= 19868 19869
* 229 263
+ 19871 8
+ 19871 1
+ 5 19873
= 19872 19874
all 19875
spec 34 14462 2138
spec 19876 13512 19877
spec 19870 14322 19878
subst 19854 19856 19720 19867 19879
refl 19850
law 19881
subst 19853 19849 19720 19880 19882
+ 19734 14365
+ 14346 19860
= 19884 19885
spec 19876 64 19877
spec 19886 19842 19887
subst 19848 19850 19721 19883 19888
* 783 1
+ 14322 19890
+ 14462 19891
+ 19734 19713
= 19893 19860
= 19713 1
+ 64 13512
+ 14322 19896
+ 14346 13531
+ 14347 19898
= 19899 1
+ 14322 13512
+ 64 19901
+ 14347 13531
+ 14346 19903
= 19904 14365
spec 16533 13512 16534
refl 19902
law 19907
subst 19905 19901 19842 19906 19908
+ 14347 14365
= 19910 19752
spec 16712 64 16713
spec 19911 13512 19912
subst 19900 19902 19843 19909 19913
= 19713 15669
= 19712 1
* 7233 1
* 19727 5
= 19918 1
+ 59 13846
+ 69 14167
= 19921 1
+ 64 13846
+ 14346 14167
= 19924 14365
refl 19923
law 19926
subst 19925 13846 13512 14176 19927
= 19921 14180
refl 19920
law 19930
subst 19929 59 64 15729 19931
subst 19922 19923 19896 19928 19932
spec 19817 1 19823
subst 19919 19920 19896 19933 19934
= 19712 64
refl 19890
law 19937
subst 19936 783 7233 19835 19938
subst 19916 19917 19896 19935 19939
refl 19891
law 19941
subst 19915 19890 19896 19940 19942
subst 19895 19897 19843 19914 19943
refl 19892
law 19945
subst 19894 19891 19843 19944 19946
+ 1 19713
= 19714 19948
+ 9964 19891
refl 19950
law 19951
subst 19949 9964 14462 19774 19952
subst 19718 19892 19844 19947 19953
subst 19718 19844 19721 19889 19954
subst 19718 19721 19722 19841 19955
subst 19716 113 17 19717 19956
subst 19706 783 127 19711 19957
mp 19702 19703 19958
intro 19959
mp 19699 2138 19960
intro 19961
gen 19962
mp 116 2138 19963
intro 19964
dne 19965
mp 19693 2138 19966
intro 19967
gen 19968
mp 131 2138 19969
intro 19970
dne 19971
intro 19972
intro 19973
gen 19974
gen 19975
gen 19976
gen 19977
mp 158 19688 19978
intro 19979
+ 229 112
+ 19981 1
= 19982 133
imp 19983 89
all 19984
imp 19985 89
+ 256 127
+ 19987 1
= 19988 19981
imp 19989 89
all 19990
imp 19991 89
+ 19981 8
= 19993 133
spec 19990 8 2138
+ 19987 18
= 19996 1541
+ 13472 1
= 19996 19998
= 19996 1
+ 5 9098
+ 1 20001
+ 783 113
+ 13472 9116
= 1 20004
= 20004 1
+ 7233 1541
+ 19727 7215
= 20008 1
+ 1 9098
+ 5 20010
spec 32 9098 13956
+ 229 1541
+ 5 20013
+ 256 7215
+ 17 20015
= 20016 25
= 20015 1
+ 1 19981
+ 5 19987
= 20020 8
spec 13792 112 13793
refl 20019
law 20023
subst 20021 19981 9098 20022 20024
+ 256 8
+ 5 5754
= 20026 20027
+ 263 8
+ 5 7899
= 20029 20030
all 20031
spec 34 229 2138
spec 20032 1 20033
spec 20028 112 20034
subst 20018 20019 20010 20025 20035
refl 20014
law 20037
subst 20017 20013 20010 20036 20038
+ 19727 1
+ 17 5754
= 20040 20041
spec 13588 229 13589
spec 20042 1541 20043
subst 20009 20014 20011 20039 20044
subst 20009 20011 20002 20012 20045
+ 7233 113
+ 19727 9116
= 20048 20040
refl 20047
law 20050
subst 20049 113 1541 19306 20051
+ 1 9116
= 20004 20053
refl 20003
law 20055
subst 20054 783 7233 19835 20056
subst 20006 20047 20007 20052 20057
subst 20006 20007 20002 20046 20058
subst 20005 20003 20002 20059 20056
+ 9098 13
+ 9104 466
= 20062 1
+ 1 7233
+ 112 20064
+ 5 19727
+ 127 20066
= 20067 1
+ 112 7233
+ 1 20069
+ 127 19727
+ 5 20071
= 20072 8
+ 127 25
= 20074 19640
spec 14099 5 14100
spec 20075 229 20076
refl 20070
law 20078
subst 20073 20069 20001 20077 20079
spec 14109 7233 14110
subst 20068 20070 20002 20080 20081
+ 229 13
+ 112 20083
+ 256 466
+ 127 20085
= 20086 128
= 20085 1
+ 1 783
+ 5 13472
= 20090 8
refl 20089
law 20092
subst 20091 783 7233 19835 20093
spec 20028 5 20034
subst 20088 20089 20064 20094 20095
refl 20084
law 20097
subst 20087 20083 20064 20096 20098
+ 9104 1
+ 127 5754
= 20100 20101
+ 783 1
= 20103 14096
all 20104
spec 23 112 2138
spec 20105 229 20106
spec 20102 13 20107
subst 20063 20084 20065 20099 20108
subst 20063 20065 20002 20082 20109
+ 9098 8
+ 9104 18
= 20112 20100
refl 20111
law 20114
subst 20113 8 13 13898 20115
+ 1 18
= 19996 20117
refl 19993
law 20119
subst 20118 19981 9098 20022 20120
subst 20000 20111 20061 20116 20121
subst 20000 20061 20002 20110 20122
subst 20000 20002 20003 20060 20123
subst 19999 113 17 19717 20124
subst 19997 783 127 19711 20125
mp 19994 19995 20126
intro 20127
mp 19992 2138 20128
intro 20129
gen 20130
mp 116 2138 20131
intro 20132
dne 20133
mp 19986 2138 20134
intro 20135
gen 20136
mp 131 2138 20137
intro 20138
dne 20139
intro 20140
intro 20141
gen 20142
gen 20143
gen 20144
gen 20145
mp 145 19980 20146
intro 20147
= 14107 17
spec 18090 8 2138
+ 229 18
= 20151 1
= 20151 13
= 1 11238
subst 20154 9116 112 2138 11364
subst 5210 112 9116 20155 7212
+ 1 7215
+ 11238 5
= 1 20158
= 20158 1
+ 9101 5
= 20161 1
+ 5 7218
spec 32 127 13956
+ 17 783
= 20165 25
spec 13863 1 13864
refl 14108
law 20168
subst 20166 128 7218 20167 20169
+ 9101 1
+ 17 2741
= 20171 20172
spec 13588 127 13589
spec 20173 1 20174
subst 20162 14108 20163 20170 20175
subst 20162 20163 20157 20164 20176
= 20158 13
spec 13863 5 13864
refl 14414
law 20180
subst 20178 9116 7215 20179 20181
subst 20160 19662 20157 20177 20182
subst 20159 14414 20157 20183 20181
+ 127 13
+ 229 466
= 20186 1
+ 5 11238
= 20188 8
refl 20053
law 20190
subst 20189 9116 7215 20179 20191
all 20028
spec 34 127 2138
spec 20193 1 20194
spec 14098 5 20195
subst 20187 20053 20157 20192 20196
= 20151 2741
refl 14107
law 20199
subst 20198 8 13 13898 20200
subst 20152 20185 20157 20197 20201
subst 20152 20157 14414 20184 20202
subst 20153 9116 112 20156 20203
subst 20152 113 17 19717 20204
mp 20149 20150 20205
intro 20206
mp 18092 2138 20207
intro 20208
gen 20209
mp 116 2138 20210
intro 20211
dne 20212
mp 13171 2138 20213
intro 20214
gen 20215
mp 116 2138 20216
intro 20217
dne 20218
intro 20219
intro 20220
gen 20221
gen 20222
gen 20223
mp 126 20148 20224
intro 20225
spec 106 0 2138
subst 2765 5 1 2138 2859
mp 290 20227 20228
intro 20229
intro 20230
gen 20231
gen 20232
mp 111 20226 20233
intro 20234
= 16273 193
spec 100 51 2138
= 1 6
subst 20238 193 530 16289 19461
subst 16277 530 193 20239 16275
mp 20236 20237 20240
intro 20241
gen 20242
mp 103 20235 20243
intro 20244
spec 95 1 2138
spec 3 1 2138
mp 3 20246 20247
intro 20248
gen 20249
mp 98 20245 20250
intro 20251
spec 90 0 2138
mp 19225 20253 2848
intro 20254
gen 20255
mp 93 20252 20256
intro 20257
* 69 193
* 5 193
* 17 20260
= 20259 20261
imp 84 20262
all 20263
* 59 0
* 1 0
* 5 20266
= 20265 20267
ind 84
* 69 0
= 20270 1
* 5 0
* 17 0
= 20273 70
= 1 20272
mul0 1
law 20276
refl 20266
law 20278
subst 20275 20266 0 20277 20279
refl 20272
law 20281
subst 20274 0 20266 20280 20282
= 1 20273
subst 20284 20272 0 9494 20282
subst 9034 20272 20267 20283 20285
mul0 59
law 20287
subst 20271 0 20267 20286 20288
mp 20268 20269 20289
* 685 6
= 20291 1
+ 82 69
* 685 5
+ 20294 685
= 20295 1
+ 83 69
+ 16962 685
= 20298 1
+ 59 5
* 17 20300
+ 69 17
* 112 20302
= 20303 629
* 17 6
= 1 20305
mulS 5 1
law 20307
refl 20260
law 20309
subst 20306 20260 20300 20308 20310
refl 20301
law 20312
subst 20304 20300 20260 20311 20313
= 1 20303
+ 69 1
* 112 20316
+ 16962 629
= 20317 20318
spec 14550 59 14551
spec 20319 5 20320
subst 20315 20301 20297 20321 20313
subst 20299 20301 20261 20314 20322
= 20295 16034
refl 20293
law 20325
subst 20324 82 83 2138 20326
subst 20296 20297 20261 20323 20327
mulS 69 1
law 20329
subst 20292 20293 20261 20328 20330
intro 20331
gen 20332
mp 20264 20290 20333
gen 20334
gen 20335
mp 87 20258 20336
intro 20337
* 9393 5
= 20339 1
* 1 18
* 5 9393
= 20342 1
+ 15637 64
+ 14322 14346
= 20345 1
+ 70 64
+ 148 14346
+ 148 1
= 20348 20349
spec 66 1 2138
spec 65 5 20351
refl 20347
law 20353
subst 20350 64 59 20352 20354
+ 1 14346
= 20345 20356
spec 65 17 20351
refl 20344
law 20359
subst 20357 15637 70 20358 20360
subst 20346 20347 77 20355 20361
* 5 113
+ 14322 59
= 20363 20364
spec 73 17 13735
spec 20365 5 20366
subst 20343 20344 77 20362 20367
* 9393 1
* 1 9393
= 20369 20370
spec 66 18 2138
spec 20371 1 20372
subst 20340 20341 77 20368 20373
gen 20374
gen 20375
gen 20376
mp 81 20338 20377
intro 20378
* 17 19484
* 17 193
+ 69 20381
= 20380 20382
imp 72 20383
all 20384
* 5 292
+ 59 20272
= 20386 20387
ind 72
* 17 289
= 20390 1
= 69 1
+ 59 0
+ 69 0
= 20394 20316
refl 20393
law 20396
subst 20395 0 20272 20285 20397
= 1 20394
add0 59
law 20400
subst 20399 20393 59 20401 20397
subst 20392 20393 20387 20398 20402
= 20390 70
refl 20386
law 20405
subst 20404 292 1 2848 20406
subst 20391 59 20387 20403 20407
mp 20388 20389 20408
* 112 19498
= 20410 1
* 17 9
s 18
* 112 20413
= 20414 1
+ 68 17
* 112 18
+ 20417 112
= 20418 1
+ 71 17
+ 685 148
+ 20421 112
= 20422 1
+ 70 17
+ 69 20424
+ 148 112
+ 685 20426
+ 685 1
= 20427 20428
* 112 6
= 1 20430
mulS 17 1
law 20432
refl 20381
law 20434
subst 20431 20381 20424 20433 20435
refl 20425
law 20437
subst 20429 20424 20381 20436 20438
+ 20421 1
+ 685 20349
= 20440 20441
+ 1127 5
+ 20443 1
+ 1127 8
= 20444 20445
all 20446
spec 23 69 2138
spec 20447 70 20448
spec 20442 17 20449
subst 20423 20425 20382 20439 20450
= 20418 1541
refl 20416
law 20453
subst 20452 68 71 2138 20454
subst 20419 20420 20382 20451 20455
mulS 17 8
law 20457
subst 20415 20416 20382 20456 20458
= 20410 629
addS 5 1
law 20461
refl 20380
law 20463
subst 20460 19484 9 20462 20464
subst 20411 20412 20382 20459 20465
intro 20466
gen 20467
mp 20385 20409 20468
gen 20469
gen 20470
mp 75 20379 20471
intro 20472
= 20260 18464
imp 65 20474
all 20475
= 20266 48
ind 65
= 20272 1
* 0 5
= 1 20480
refl 48
law 20482
subst 20481 48 0 9505 20483
subst 20479 0 48 20484 20277
mp 20477 20478 20485
= 20305 1
= 20302 1
+ 64 5
* 6 17
= 1 20490
spec 62 1 2138
spec 61 5 20492
refl 18464
law 20494
subst 20491 18464 20489 20493 20495
= 20302 42
refl 20300
law 20498
subst 20497 59 64 2138 20499
subst 20488 20489 18464 20496 20500
subst 20487 20300 18464 20501 20308
intro 20502
gen 20503
mp 20476 20486 20504
gen 20505
mp 67 20473 20506
intro 20507
* 6 193
+ 20260 193
= 20509 20510
imp 61 20511
all 20512
+ 20266 0
= 18579 20514
ind 61
= 18583 1
+ 20272 0
= 1 20518
add0 20266
law 20520
refl 20514
law 20522
subst 20519 20514 20266 20521 20523
subst 9034 20266 20514 20524 20280
subst 20517 0 20514 20525 18587
mp 20515 20516 20526
* 168 6
= 20528 1
+ 16497 168
= 20530 1
+ 60 6
+ 69 5
+ 20533 168
= 20534 1
+ 60 5
s 20536
+ 20533 17
s 20538
= 20539 1
+ 20300 1
s 20541
+ 20302 5
s 20543
= 20544 1
+ 20300 193
+ 20302 6
= 20547 19486
refl 20546
law 20549
subst 20548 20300 20260 20311 20550
= 1 20547
addS 20300 1
law 20553
subst 20552 20546 20542 20554 20550
subst 20545 20546 20510 20551 20555
= 20539 193
+ 20533 1
+ 20316 5
= 20558 20559
+ 766 1
+ 20428 5
= 20561 20562
all 20563
spec 29 59 2138
spec 20564 1 20565
spec 20560 5 20566
refl 20537
law 20568
subst 20557 20536 20541 20567 20569
subst 20540 20542 20510 20556 20570
addS 60 5
law 20572
subst 20535 20537 20510 20571 20573
= 20530 19490
subst 20575 58 60 2138 18706
subst 20531 20532 20510 20574 20576
mulS 6 1
law 20578
subst 20529 18704 20510 20577 20579
intro 20580
gen 20581
mp 20513 20527 20582
gen 20583
mp 63 20508 20584
intro 20585
* 51 193
= 20587 193
imp 56 20588
all 20589
* 51 0
= 20591 0
ind 56
mul0 51
law 20594
mp 20592 20593 20595
* 51 6
= 20597 1
+ 55 51
+ 401 51
= 20600 1
+ 55 0
s 20602
+ 401 0
s 20604
= 20605 1
s 55
= 402 193
refl 20607
law 20609
subst 20608 55 1 2138 20610
= 20605 193
add0 55
law 20613
refl 20603
law 20615
subst 20612 20602 55 20614 20616
subst 20606 20607 193 20611 20617
addS 55 0
law 20619
subst 20601 20603 193 20618 20620
mulS 51 1
law 20622
subst 20598 20599 193 20621 20623
intro 20624
gen 20625
mp 20590 20596 20626
mp 57 20586 20627
intro 20628
= 13681 1
+ 20266 1
+ 20272 5
= 20632 1
= 20632 13
refl 20631
law 20635
subst 20634 20266 0 20277 20636
subst 20633 2 1 20247 20637
mulS 1 0
law 20639
subst 20630 20631 1 20638 20640
gen 20641
mp 54 20629 20642
intro 20643
* 0 193
= 20645 0
imp 49 20646
all 20647
* 0 0
= 20649 0
ind 49
mul0 0
law 20652
mp 20650 20651 20653
* 0 6
= 20655 1
+ 48 0
+ 20480 0
= 20658 1
add0 48
law 20660
subst 20659 48 0 2138 20661
mulS 0 1
law 20663
subst 20656 20657 0 20662 20664
intro 20665
gen 20666
mp 20648 20654 20667
mp 50 20644 20668
intro 20669
= 113 25
imp 20671 2559
= 128 8
= 127 5
imp 20673 20674
all 20675
spec 40 17 2138
spec 20676 5 20677
spec 20672 1 20678
spec 14 5 16274
subst 1539 13 8 20680 2138
subst 9407 42 8 20681 19574
mp 36 20679 20682
intro 20683
gen 20684
gen 20685
gen 20686
mp 47 20670 20687
intro 20688
+ 17 193
= 20690 19484
imp 20691 37
imp 38 20692
all 20693
= 289 292
imp 20695 104
ind 38
subst 2765 292 1 2848 2138
subst 2769 289 1 20698 2862
intro 20699
mp 20696 20697 20700
= 19534 9
inj 25 8
law 20703
+ 112 6
= 20705 1
subst 20706 19484 9 20462 2138
= 1 20705
addS 17 1
law 20709
refl 20690
law 20711
subst 20708 20690 19534 20710 20712
subst 19537 20690 9 20707 20713
mp 20702 20704 20714
mp 36 2138 20715
intro 20716
intro 20717
gen 20718
mp 20694 20701 20719
gen 20720
gen 20721
mp 41 20689 20722
intro 20723
+ 112 18
= 20725 1
+ 9393 5
= 20727 1
+ 466 1
+ 17 112
+ 20730 1
= 20731 14392
spec 13588 17 13589
spec 20732 1 20733
= 20727 13
spec 11534 5 11535
refl 19
law 20737
subst 20735 18 466 20736 20738
subst 20728 20729 31 20734 20739
= 1 20727
+ 9393 1
= 20742 14391
spec 14416 5 14417
spec 20743 1 20744
subst 20741 19 20 20745 20738
subst 20726 19 31 20740 20746
gen 20747
gen 20748
gen 20749
mp 35 20724 20750
intro 20751
+ 17 13
+ 135 17
= 1 20754
spec 14416 1 14417
spec 13587 5 20756
refl 26
law 20758
subst 20755 26 20753 20757 20759
= 20725 113
refl 20
law 20762
subst 20761 8 13 13898 20763
subst 20726 20753 26 20760 20764
subst 20728 20 26 20765 20745
gen 20766
gen 20767
gen 20768
mp 30 20752 20769
intro 20770
+ 18 193
+ 17 19484
= 20772 20773
imp 21 20774
all 20775
+ 8 0
+ 5 292
= 20777 20778
ind 21
+ 18 0
= 20781 1
subst 2849 292 1 2848 2852
refl 8
law 20784
subst 9385 1 292 20783 20785
add0 8
law 20787
subst 20782 8 20778 20786 20788
mp 20779 20780 20789
+ 9393 6
= 20791 1
s 19
s 20727
= 20794 1
s 20
s 20725
= 20797 1
+ 17 9
+ 112 20413
= 20800 113
= 1 19498
subst 20802 19484 9 20462 19510
refl 20799
law 20804
subst 20801 9 19484 20803 20805
= 1 20800
addS 17 8
law 20808
subst 20807 20799 20796 20809 20805
subst 20798 20799 20773 20806 20810
= 20794 193
refl 20793
law 20813
subst 20812 19 20 2138 20814
subst 20795 20796 20773 20811 20815
addS 18 1
law 20817
subst 20792 20793 20773 20816 20818
intro 20819
gen 20820
mp 20776 20790 20821
gen 20822
gen 20823
mp 24 20771 20824
intro 20825
= 19484 16220
imp 14 20827
all 20828
= 292 2
ind 14
+ 0 5
= 1 20832
refl 2
law 20834
subst 20833 2 1 20247 20835
subst 290 1 2 20836 2848
mp 20830 20831 20837
= 20413 1
s 13
= 1 16223
spec 11 1 2138
spec 10 5 20842
subst 20841 16220 20840 20843 16291
= 20413 193
refl 9
law 20846
subst 20845 8 13 2138 20847
subst 20839 20840 16220 20844 20848
subst 19499 9 16220 20849 20462
intro 20850
gen 20851
mp 20829 20838 20852
gen 20853
mp 16 20826 20854
intro 20855
+ 6 193
s 19484
= 20857 20858
imp 10 20859
all 20860
+ 193 0
= 20862 16278
ind 10
+ 6 0
= 20865 1
subst 19440 1 292 20783 19461
add0 193
law 20868
subst 20866 193 16278 20867 20869
mp 20863 20864 20870
+ 168 6
= 20872 1
s 7
s 16226
= 20875 1
s 9
s 20413
= 20878 193
refl 20877
law 20880
subst 20879 9 19484 20803 20881
= 20875 193
refl 20874
law 20884
subst 20883 7 9 2138 20885
subst 20876 20877 20858 20882 20886
addS 6 1
law 20888
subst 20873 20874 20858 20887 20889
intro 20890
gen 20891
mp 20861 20871 20892
gen 20893
mp 12 20856 20894
intro 20895
+ 0 193
= 20897 193
imp 3 20898
all 20899
+ 0 0
= 20901 0
ind 3
add0 0
law 20904
mp 20902 20903 20905
+ 0 6
= 20907 1
s 2
s 20832
= 20910 193
refl 20909
law 20912
subst 20911 2 1 2138 20913
addS 0 1
law 20915
subst 20908 20909 193 20914 20916
intro 20917
gen 20918
mp 20900 20906 20919
mp 4 20896 20920"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 6 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)) → False)) → False) → False)) → False) → (((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (n4 = n5))))))))) → (((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((n3 = 0) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)))) ∧ ((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))))))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))) → (((((n3 = 0) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (n4 = n5))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (n4 = n5)))))))) ∧ (n3 = 0))) → False)))))) :=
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
