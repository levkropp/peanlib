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
v n4
s 23
+ 24 3
v n5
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
v n6
= 44 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 3
v n3
s 52
* 53 23
s 54
= 51 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 13
= 26 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
+ 53 3
= 69 29
imp 70 9
all 71
imp 72 9
+ 34 52
= 13 74
imp 75 9
all 76
imp 77 9
imp 78 9
imp 73 79
imp 80 9
v n16
* 27 82
s 83
= 51 84
imp 85 9
all 86
imp 87 9
v n17
* 3 84
+ 90 13
= 89 91
imp 92 9
all 93
imp 94 9
imp 95 9
imp 88 96
imp 97 9
v n10
s 99
* 100 82
s 101
= 44 102
imp 103 9
all 104
imp 105 9
* 3 102
+ 107 5
= 89 108
imp 109 9
all 110
imp 111 9
imp 112 9
imp 106 113
imp 114 9
+ 5 13
= 116 3
imp 117 9
+ 3 13
= 119 5
imp 118 120
imp 121 9
imp 115 122
imp 123 9
imp 124 9
imp 98 125
imp 126 9
imp 127 9
all 128
imp 129 9
imp 130 9
all 131
imp 132 9
* 13 5
s 134
+ 135 3
s 53
* 137 23
s 138
= 136 139
imp 140 9
all 141
imp 142 9
* 3 139
+ 144 134
= 26 145
imp 146 9
all 147
imp 148 9
imp 149 9
imp 143 150
imp 151 9
imp 152 9
imp 133 153
imp 154 9
imp 155 9
imp 68 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 161 9
all 162
imp 163 9
imp 49 164
all 165
imp 166 9
imp 81 167
imp 168 9
imp 169 9
imp 22 170
imp 171 9
imp 172 9
all 173
imp 174 9
imp 175 9
all 176
imp 177 9
imp 178 153
imp 179 9
imp 180 9
imp 68 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 186 9
all 187
imp 188 9
imp 49 189
all 190
imp 191 9
imp 42 192
imp 193 9
imp 194 9
imp 22 195
imp 196 9
imp 197 9
all 198
imp 199 9
imp 200 9
all 201
imp 202 9
v n11
* 27 204
s 205
= 51 206
imp 207 9
all 208
imp 209 9
v n12
* 3 206
+ 212 13
= 211 213
imp 214 9
all 215
imp 216 9
imp 217 9
imp 210 218
imp 219 9
* 100 204
s 221
= 44 222
imp 223 9
all 224
imp 225 9
* 3 222
+ 227 5
= 211 228
imp 229 9
all 230
imp 231 9
imp 232 9
imp 226 233
imp 234 9
imp 235 122
imp 236 9
imp 237 9
imp 220 238
imp 239 9
imp 240 9
all 241
imp 242 9
imp 243 9
all 244
imp 245 9
imp 246 153
imp 247 9
imp 248 9
imp 68 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 254 9
all 255
imp 256 9
imp 49 257
all 258
imp 259 9
imp 81 260
imp 261 9
imp 262 9
imp 22 263
imp 264 9
imp 265 9
all 266
imp 267 9
imp 268 9
all 269
imp 270 9
* 23 52
s 272
+ 273 3
s 27
* 275 5
s 276
= 274 277
imp 278 9
all 279
imp 280 9
* 3 277
+ 282 272
= 13 283
imp 284 9
all 285
imp 286 9
imp 287 9
imp 281 288
imp 289 9
s 45
= 44 291
imp 292 9
all 293
imp 294 9
imp 295 189
all 296
imp 297 9
imp 290 298
imp 299 9
imp 300 9
imp 22 301
imp 302 9
imp 303 9
all 304
imp 305 9
imp 306 9
all 307
imp 308 9
imp 271 309
imp 203 310
all 311
all 312
all 313
all 314
all 315"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
* 563 5
s 734
= 562 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 127
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 7 512
imp 749 89
all 750
imp 751 89
= 665 735
imp 753 89
all 754
imp 755 89
+ 740 112
= 17 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 756 762
imp 763 89
v n16
* 563 765
s 766
= 169 767
imp 768 89
all 769
imp 770 89
v n17
* 1 767
+ 773 17
= 772 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 771 779
imp 780 89
v n10
s 782
* 783 765
s 784
= 7 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 5
= 772 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
+ 5 17
= 799 1
imp 800 89
= 42 5
imp 801 802
imp 803 89
imp 798 804
imp 805 89
imp 806 89
imp 781 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
+ 407 1
s 283
* 817 127
s 818
= 816 819
imp 820 89
all 821
imp 822 89
* 1 819
+ 824 69
= 364 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 823 830
imp 831 89
imp 832 89
imp 815 833
imp 834 89
imp 835 89
imp 469 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 752 844
all 845
imp 846 89
imp 764 847
imp 848 89
imp 849 89
imp 733 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 858 833
imp 859 89
imp 860 89
imp 469 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 752 869
all 870
imp 871 89
imp 748 872
imp 873 89
imp 874 89
imp 733 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
hyp
* 364 127
s 884
+ 885 1
s 512
s 887
* 888 5
s 889
= 886 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 884
= 17 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
s 519
= 7 904
imp 905 89
all 906
imp 907 89
* 563 772
s 909
= 169 910
imp 911 89
all 912
imp 913 89
v n18
* 1 910
+ 916 17
= 915 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 914 922
imp 923 89
* 783 772
s 925
= 7 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 5
= 915 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
imp 939 804
imp 940 89
imp 941 89
imp 924 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 833
imp 951 89
imp 952 89
imp 469 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 752 961
all 962
imp 963 89
imp 764 964
imp 965 89
imp 966 89
imp 733 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 833
imp 976 89
imp 977 89
imp 469 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 908 986
all 987
imp 988 89
imp 903 989
imp 990 89
imp 991 89
imp 733 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
* 512 364
s 1001
+ 1002 1
s 904
* 1004 5
s 1005
= 1003 1006
imp 1007 89
all 1008
imp 1009 89
* 1 1006
+ 1011 1001
= 17 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1010 1017
imp 1018 89
s 690
= 7 1020
imp 1021 89
all 1022
imp 1023 89
* 563 915
s 1025
= 169 1026
imp 1027 89
all 1028
imp 1029 89
v n19
* 1 1026
+ 1032 17
= 1031 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1030 1038
imp 1039 89
* 783 915
s 1041
= 7 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 5
= 1031 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
imp 1055 804
imp 1056 89
imp 1057 89
imp 1040 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 833
imp 1067 89
imp 1068 89
imp 469 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 752 1077
all 1078
imp 1079 89
imp 764 1080
imp 1081 89
imp 1082 89
imp 733 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 833
imp 1092 89
imp 1093 89
imp 469 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1024 1102
all 1103
imp 1104 89
imp 1019 1105
imp 1106 89
imp 1107 89
imp 733 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
v n9
s 1117
= 169 1118
imp 1119 89
all 1120
imp 1121 89
= 7 381
imp 1123 89
all 1124
imp 1125 89
* 1 381
+ 1127 5
= 512 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 325
imp 1122 1136
all 1137
all 1138
imp 1139 89
imp 1019 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
s 1020
* 1148 5
s 1149
= 665 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 112
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
= 169 783
imp 1164 89
all 1165
imp 1166 89
imp 528 325
imp 1167 1168
all 1169
all 1170
imp 1171 89
imp 1163 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 1117 692
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 689 1185
imp 1186 89
imp 1187 325
imp 683 1188
all 1189
all 1190
imp 1191 89
imp 679 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
all 1200
all 1201
spec 715 5 883
spec 1202 1 1203
spec 713 561 1204
spec 1180 348 1205
* 519 512
s 1207
+ 1208 1
= 1209 1150
imp 1210 89
all 1211
imp 1212 89
+ 1155 1207
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1213 1219
imp 1220 89
= 7 1118
imp 1222 89
all 1223
imp 1224 89
* 563 1031
s 1226
= 169 1227
imp 1228 89
all 1229
imp 1230 89
v n20
* 1 1227
+ 1233 17
= 1232 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1231 1239
imp 1240 89
* 783 1031
s 1242
= 7 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 5
= 1232 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
imp 1256 804
imp 1257 89
imp 1258 89
imp 1241 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 833
imp 1268 89
imp 1269 89
imp 469 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 752 1278
all 1279
imp 1280 89
imp 764 1281
imp 1282 89
imp 1283 89
imp 733 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 833
imp 1293 89
imp 1294 89
imp 469 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1225 1303
all 1304
imp 1305 89
imp 1221 1306
imp 1307 89
imp 1308 89
imp 733 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
* 690 519
s 1318
+ 1319 1
s 1118
* 1321 5
s 1322
= 1320 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 1318
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
= 7 783
imp 1337 89
all 1338
imp 1339 89
* 563 1232
s 1341
= 169 1342
imp 1343 89
all 1344
imp 1345 89
v n21
* 1 1342
+ 1348 17
= 1347 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1346 1354
imp 1355 89
* 783 1232
s 1357
= 7 1358
imp 1359 89
all 1360
imp 1361 89
* 1 1358
+ 1363 5
= 1347 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1362 1369
imp 1370 89
imp 1371 804
imp 1372 89
imp 1373 89
imp 1356 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 833
imp 1383 89
imp 1384 89
imp 469 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 752 1393
all 1394
imp 1395 89
imp 764 1396
imp 1397 89
imp 1398 89
imp 733 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 833
imp 1408 89
imp 1409 89
imp 469 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1340 1418
all 1419
imp 1420 89
imp 1336 1421
imp 1422 89
imp 1423 89
imp 733 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
= 112 726
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 724 1437
imp 1438 89
= 112 1214
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1213 1444
imp 1445 89
= 512 462
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 460 1451
imp 1452 89
= 512 825
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 823 1458
imp 1459 89
imp 1460 89
imp 1292 1461
imp 1462 89
imp 1463 89
imp 1453 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1225 1472
all 1473
imp 1474 89
imp 1446 1475
imp 1476 89
imp 1477 89
imp 1439 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
spec 1430 5 883
spec 1481 1 883
* 51 112
s 1486
= 718 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 51
= 127 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
= 216 904
imp 1501 89
all 1502
imp 1503 89
= 216 1020
imp 1505 89
all 1506
imp 1507 89
* 51 127
s 1509
= 7 1510
imp 1511 89
all 1512
imp 1513 89
* 1 1510
+ 1515 5
= 364 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1514 1521
imp 1522 89
* 51 17
s 1524
= 7 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 5
= 112 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1523 1538
imp 1508 1539
spec 1138 0 883
spec 1540 51 1541
spec 220 512 883
mp 1504 1542 1543
mp 1500 1544 883
mp 733 883 1545
mp 1019 883 883
= 1 519
imp 1548 89
= 7 690
imp 1550 89
all 1551
imp 1552 89
* 283 512
s 1554
= 169 1555
imp 1556 89
all 1557
imp 1558 89
* 1 1555
+ 1560 17
= 519 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1559 1566
imp 1567 89
* 817 512
s 1569
= 816 1570
imp 1571 89
all 1572
imp 1573 89
* 1 1570
+ 1575 69
= 519 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1574 1581
imp 1582 89
imp 1583 89
imp 1091 1584
imp 1585 89
imp 1586 89
imp 1568 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
= 7 1117
imp 1595 89
all 1596
imp 1597 89
* 283 519
s 1599
= 169 1600
imp 1601 89
all 1602
imp 1603 89
* 1 1600
+ 1605 17
= 690 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1604 1611
imp 1612 89
* 817 519
s 1614
= 816 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 69
= 690 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
imp 1628 89
imp 1292 1629
imp 1630 89
imp 1631 89
imp 1613 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1598 1640
spec 1641 1 883
mp 1553 1642 883
* 561 364
s 1644
= 169 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 17
= 512 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
* 887 5
s 1659
= 665 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 112
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
= 7 519
imp 1674 89
all 1675
imp 1676 89
v n11
s 1678
* 1679 1031
s 1680
= 7 1681
imp 1682 89
all 1683
imp 1684 89
* 1 1681
+ 1686 5
= 1232 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1694 804
imp 1695 89
imp 1696 89
imp 1241 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 833
imp 1706 89
imp 1707 89
imp 469 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1677 1716
all 1717
imp 1718 89
imp 1673 1719
imp 1720 89
imp 1721 89
imp 733 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
s 561
* 1731 364
s 1732
= 816 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 69
= 512 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
imp 1746 89
imp 1730 1747
imp 1748 89
imp 1749 89
imp 1658 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
* 563 512
s 1759
= 169 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 17
= 519 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
* 904 5
s 1774
= 665 1775
imp 1776 89
all 1777
imp 1778 89
* 1 1775
+ 1780 112
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1779 1786
imp 1787 89
v n12
s 1789
* 1790 1232
s 1791
= 7 1792
imp 1793 89
all 1794
imp 1795 89
* 1 1792
+ 1797 5
= 1347 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1796 1803
imp 1804 89
imp 1805 804
imp 1806 89
imp 1807 89
imp 1356 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 833
imp 1817 89
imp 1818 89
imp 469 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1553 1827
all 1828
imp 1829 89
imp 1788 1830
imp 1831 89
imp 1832 89
imp 733 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
s 563
* 1842 512
s 1843
= 816 1844
imp 1845 89
all 1846
imp 1847 89
* 1 1844
+ 1849 69
= 519 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1848 1855
imp 1856 89
imp 1857 89
imp 1841 1858
imp 1859 89
imp 1860 89
imp 1773 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
= 665 1645
imp 1870 89
all 1871
imp 1872 89
+ 1650 112
= 512 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1873 1879
imp 1880 89
s 148
+ 1882 1
= 1883 1733
imp 1884 89
all 1885
imp 1886 89
+ 1738 148
= 512 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
imp 1730 1896
imp 1897 89
imp 1898 89
imp 1881 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
spec 1867 5 883
spec 1902 1 883
= 665 783
imp 1907 89
all 1908
imp 1909 89
= 562 1679
imp 1911 89
all 1912
imp 1913 89
* 561 519
s 1915
= 7 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 5
= 690 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
= 7 1645
imp 1930 89
all 1931
imp 1932 89
+ 1650 5
= 512 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
imp 1929 1941
imp 1914 1942
= 169 1790
imp 1944 89
all 1945
imp 1946 89
* 168 690
s 1948
= 7 1949
imp 1950 89
all 1951
imp 1952 89
* 1 1949
+ 1954 5
= 1117 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1953 1960
imp 1961 89
imp 1962 528
imp 1947 1963
all 1964
spec 1965 17 883
spec 1943 5 1966
mp 1910 1967 883
mp 1568 1968 883
mp 469 883 1969
mp 1091 883 883
+ 817 1
= 1972 783
imp 1973 89
all 1974
imp 1975 89
+ 1731 1
= 1977 1679
imp 1978 89
all 1979
imp 1980 89
* 1731 519
s 1982
= 7 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 5
= 690 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
= 7 1733
imp 1997 89
all 1998
imp 1999 89
+ 1738 5
= 512 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 2000 2006
imp 2007 89
imp 1996 2008
imp 1981 2009
spec 1965 168 883
spec 2010 59 2011
= 665 782
imp 2013 89
all 2014
imp 2015 89
= 562 5
imp 2017 89
all 2018
imp 2019 89
= 1977 6
imp 2021 89
all 2022
imp 2023 89
imp 2020 2024
spec 175 168 883
spec 2025 1117 2026
mp 2016 2027 883
mp 1976 2012 2028
mp 1583 2029 883
mp 832 1971 2030
intro 2031
mp 1093 1970 2032
intro 2033
mp 1096 1906 2034
intro 2035
mp 1904 1905 2036
intro 2037
intro 2038
mp 1583 883 883
intro 2040
intro 2041
mp 1585 883 2042
intro 2043
dne 2044
mp 1583 2039 2045
intro 2046
intro 1971
intro 2048
mp 1585 883 2049
intro 2050
dne 2051
mp 1091 2047 2052
intro 2053
mp 1586 883 883
intro 2055
intro 2056
mp 1588 883 2057
intro 2058
dne 2059
mp 1586 2054 2060
intro 2061
mp 1568 883 883
intro 2063
intro 2064
mp 1588 883 2065
intro 2066
dne 2067
mp 1568 2062 2068
intro 2069
mp 1589 2070 883
mp 1869 883 2071
intro 2072
gen 2073
mp 1591 883 2074
intro 2075
dne 2076
mp 1758 883 2077
intro 2078
gen 2079
mp 1594 1643 2080
intro 2081
dne 2082
intro 2083
= 8 690
imp 2085 89
all 2086
imp 2087 89
spec 210 1 883
spec 209 519 2089
spec 252 1 883
spec 251 519 2091
mp 1024 2092 883
mp 2088 2090 2093
mp 1549 2094 883
mp 1553 2084 2095
mp 1102 883 2096
intro 2097
= 169 384
imp 2099 89
all 2100
imp 2101 89
* 1 384
+ 2103 17
= 512 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
* 817 364
s 2112
= 816 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 69
= 512 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 89
imp 1292 2127
imp 2128 89
imp 2129 89
imp 2111 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
= 1 5
refl 1
law 2140
subst 2139 1 519 883 2141
+ 1020 1
* 1118 112
s 2144
= 2143 2145
imp 2146 89
all 2147
imp 2148 89
* 1 2145
+ 2150 690
= 127 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
* 1679 5
s 2159
= 665 2160
imp 2161 89
all 2162
imp 2163 89
* 1 2160
+ 2165 112
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2164 2171
imp 2172 89
= 7 1789
imp 2174 89
all 2175
imp 2176 89
s 765
* 2178 772
s 2179
= 7 2180
imp 2181 89
all 2182
imp 2183 89
* 1 2180
+ 2185 5
= 915 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
imp 2193 804
imp 2194 89
imp 2195 89
imp 924 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 833
imp 2205 89
imp 2206 89
imp 469 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2177 2215
all 2216
imp 2217 89
imp 2173 2218
imp 2219 89
imp 2220 89
imp 733 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
* 690 5
s 2230
+ 2231 1
* 1321 112
s 2233
= 2232 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 2230
= 127 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
imp 2247 89
imp 2229 2248
imp 2249 89
imp 2250 89
imp 2158 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
* 783 127
s 2257
= 169 2258
imp 2259 89
all 2260
imp 2261 89
* 1 2258
+ 2263 17
= 364 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
* 1790 5
s 2272
= 665 2273
imp 2274 89
all 2275
imp 2276 89
* 1 2273
+ 2278 112
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2277 2284
imp 2285 89
v n13
= 7 2287
imp 2288 89
all 2289
imp 2290 89
s 772
* 2292 915
s 2293
= 7 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 5
= 1031 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 804
imp 2308 89
imp 2309 89
imp 1040 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 833
imp 2319 89
imp 2320 89
imp 469 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2291 2329
all 2330
imp 2331 89
imp 2286 2332
imp 2333 89
imp 2334 89
imp 733 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
s 783
* 2344 127
s 2345
= 816 2346
imp 2347 89
all 2348
imp 2349 89
* 1 2346
+ 2351 69
= 364 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
imp 2359 89
imp 2343 2360
imp 2361 89
imp 2362 89
imp 2271 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
spec 2369 512 883
+ 904 1
* 1020 17
s 2372
= 2371 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 519
= 112 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
* 783 5
s 2387
= 2143 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 690
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
= 7 1678
imp 2402 89
all 2403
imp 2404 89
v n15
s 2406
* 2407 765
s 2408
= 7 2409
imp 2410 89
all 2411
imp 2412 89
* 1 2409
+ 2414 5
= 772 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2413 2420
imp 2421 89
imp 2422 804
imp 2423 89
imp 2424 89
imp 781 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 833
imp 2434 89
imp 2435 89
imp 469 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2405 2444
all 2445
imp 2446 89
imp 2401 2447
imp 2448 89
imp 2449 89
imp 733 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
* 1148 17
s 2459
= 1209 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 1207
= 112 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
imp 2473 89
imp 2458 2474
imp 2475 89
imp 2476 89
imp 2386 2477
imp 2478 89
spec 2254 364 883
* 1020 127
s 2481
= 2371 2482
imp 2483 89
all 2484
imp 2485 89
* 1 2482
+ 2487 519
= 364 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
= 2143 1020
imp 2496 89
all 2497
imp 2498 89
+ 1118 1
= 2500 1118
imp 2501 89
all 2502
imp 2503 89
* 1118 364
s 2505
= 7 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 5
= 512 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
= 7 2145
imp 2520 89
all 2521
imp 2522 89
+ 2150 5
= 127 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 2519 2531
imp 2504 2532
= 364 643
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 641 2538
imp 2539 89
imp 528 2540
imp 1167 2541
all 2542
spec 2543 519 883
spec 2533 512 2544
spec 92 904 883
mp 2499 2545 2546
mp 2495 2547 883
mp 2386 883 2548
mp 2458 883 883
mp 2473 2550 883
intro 2551
mp 2476 2549 2552
intro 2553
mp 2479 2480 2554
intro 2555
mp 2256 2370 2556
intro 2557
subst 2138 519 1 2142 2558
mp 1102 883 2559
intro 2560
mp 1549 2098 2561
intro 2562
dne 2563
intro 2564
gen 2565
mp 1104 1547 2566
intro 2567
mp 1107 1546 2568
intro 2569
mp 1110 1485 2570
intro 2571
mp 1483 1484 2572
intro 2573
intro 2574
mp 1139 883 883
intro 2576
intro 2577
mp 1141 883 2578
intro 2579
dne 2580
mp 1139 2575 2581
intro 2582
intro 1547
intro 2584
mp 1141 883 2585
intro 2586
dne 2587
mp 1019 2583 2588
intro 2589
mp 1142 2590 883
mp 1432 883 2591
intro 2592
gen 2593
mp 1144 883 2594
intro 2595
dne 2596
mp 1317 883 2597
intro 2598
gen 2599
mp 1147 1206 2600
intro 2601
dne 2602
intro 2603
mp 871 883 883
intro 2605
intro 2606
mp 873 883 2607
intro 2608
dne 2609
mp 871 2604 2610
intro 2611
mp 748 883 883
intro 2613
intro 2614
mp 873 883 2615
intro 2616
dne 2617
mp 748 2612 2618
intro 2619
mp 874 883 883
intro 2621
intro 2622
mp 876 883 2623
intro 2624
dne 2625
mp 874 2620 2626
intro 2627
mp 733 883 883
intro 2629
intro 2630
mp 876 883 2631
intro 2632
dne 2633
mp 733 2628 2634
intro 2635
mp 877 2636 883
mp 1116 883 2637
intro 2638
gen 2639
mp 879 883 2640
intro 2641
dne 2642
mp 1000 883 2643
intro 2644
gen 2645
mp 882 883 2646
intro 2647
dne 2648
intro 2649
intro 2650
gen 2651
gen 2652
gen 2653
gen 2654
gen 2655
intro 2656
imp 363 268
imp 229 2658
all 2659
+ 364 17
+ 2661 1
= 2662 5
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 229 2670
imp 2671 89
imp 2672 89
all 2673
+ 512 112
+ 2675 1
= 2676 5
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 271 2681
imp 2682 89
imp 2683 89
imp 229 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
spec 281 113 883
spec 2689 5 2690
= 169 519
imp 2692 89
all 2693
imp 2694 89
imp 1962 325
imp 2695 2696
all 2697
all 2698
imp 2699 89
imp 748 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 699 650
imp 683 2709
all 2710
all 2711
imp 2712 89
all 2713
+ 364 1
= 2715 5
imp 2716 89
all 2717
imp 2718 89
= 8 364
imp 2720 89
all 2721
imp 2722 89
imp 2723 268
imp 229 2724
all 2725
+ 512 1
= 2727 5
imp 2728 89
all 2729
imp 2730 89
imp 1962 650
imp 2695 2732
all 2733
all 2734
imp 2735 89
all 2736
imp 2737 89
imp 2731 2738
imp 2726 2739
imp 229 2740
+ 519 1
= 2742 5
imp 2743 89
all 2744
imp 2745 89
* 168 1117
s 2747
= 7 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 5
= 782 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
imp 2761 650
imp 511 2762
all 2763
all 2764
imp 2765 89
all 2766
imp 2767 89
imp 2746 2768
imp 271 2769
imp 229 2770
all 2771
+ 690 1
= 2773 5
imp 2774 89
all 2775
imp 2776 89
= 1678 521
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 518 2782
imp 2783 89
imp 2784 650
imp 511 2785
all 2786
all 2787
imp 2788 89
all 2789
imp 2790 89
imp 2777 2791
imp 271 2792
imp 229 2793
all 2794
all 2795
spec 663 127 883
spec 2796 112 2797
spec 2772 17 2798
spec 2741 1 2799
mp 229 2800 883
mp 2660 2801 883
= 2715 2661
imp 2803 89
all 2804
imp 2805 89
= 2727 2675
imp 2807 89
all 2808
imp 2809 89
imp 2680 2731
imp 2810 2811
= 2742 17
imp 2813 89
all 2814
imp 2815 89
imp 108 2746
imp 2816 2817
all 2818
+ 127 5
spec 125 127 883
spec 2819 2820 2821
spec 2812 1 2822
= 2820 2820
spec 2804 5 883
refl 2820
law 2826
mp 2824 2825 2827
intro 2828
mp 2806 2823 2829
mp 2666 2830 883
mp 2719 2802 2831
+ 563 1
= 2833 1660
imp 2834 89
all 2835
imp 2836 89
+ 1665 364
= 17 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
= 169 690
imp 2846 89
all 2847
imp 2848 89
imp 2761 325
imp 2849 2850
all 2851
all 2852
imp 2853 89
imp 2845 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
* 563 112
s 2863
= 562 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 127
= 5 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
= 127 1128
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 1126 2882
imp 2883 89
= 112 1128
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 1126 2889
imp 2890 89
imp 2884 2891
imp 2695 2892
all 2893
all 2894
imp 2895 89
imp 2877 2896
imp 2897 89
imp 2898 89
all 2899
imp 2723 416
imp 229 2901
all 2902
= 8 512
imp 2904 89
all 2905
imp 2906 89
imp 2907 497
imp 229 2908
all 2909
* 887 127
s 2911
= 169 2912
imp 2913 89
all 2914
imp 2915 89
* 1 2912
+ 2917 17
= 5 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
= 364 521
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 518 2930
imp 2931 89
imp 2932 535
imp 2849 2933
all 2934
all 2935
imp 2936 89
imp 2925 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 264 2942
imp 2910 2943
imp 493 2944
imp 264 368
imp 229 2946
all 2947
= 5 2104
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2102 2953
imp 2954 89
= 512 692
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 689 2960
imp 2961 89
= 112 692
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 689 2967
imp 2968 89
imp 2962 2969
imp 511 2970
all 2971
all 2972
imp 2973 89
imp 2955 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 363 2979
imp 2948 2980
imp 359 2981
all 2982
spec 551 1 883
spec 550 5 2984
spec 2983 112 2985
spec 2945 17 2986
mp 225 2987 883
mp 2903 2988 883
= 2676 17
imp 2990 89
all 2991
imp 2992 89
= 113 2675
imp 2994 89
all 2995
imp 2996 89
+ 519 127
= 128 2998
imp 2999 89
all 3000
imp 3001 89
+ 2998 1
= 3003 5
imp 3004 89
all 3005
imp 3006 89
imp 3007 635
imp 3002 3008
= 2715 17
imp 3010 89
all 3011
imp 3012 89
imp 108 2719
imp 3013 3014
all 3015
spec 125 17 883
spec 3016 2661 3017
spec 3009 5 3018
+ 17 364
= 3020 2661
spec 2995 364 883
+ 1 112
= 113 3023
spec 15 17 883
spec 3024 364 3025
mp 3021 3022 3026
intro 3027
mp 2997 3019 3028
mp 2993 3029 883
mp 117 2989 3030
+ 887 1
= 3032 1775
imp 3033 89
all 3034
imp 3035 89
+ 1780 512
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3036 3042
imp 3043 89
= 169 1117
imp 3045 89
all 3046
imp 3047 89
* 168 782
s 3049
= 7 3050
imp 3051 89
all 3052
imp 3053 89
* 1 3050
+ 3055 5
= 1678 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3054 3061
imp 3062 89
imp 3063 325
imp 3048 3064
all 3065
all 3066
imp 3067 89
imp 3044 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
spec 3074 1 883
imp 1962 2891
imp 2695 3078
all 3079
all 3080
imp 3081 89
imp 2877 3082
imp 3083 89
spec 2857 17 883
mp 2877 883 883
= 665 690
imp 3087 89
all 3088
imp 3089 89
= 7 1555
imp 3091 89
all 3092
imp 3093 89
+ 1560 5
= 364 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
= 127 3095
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3094 3107
imp 3108 89
imp 3102 3109
imp 3090 3110
= 364 692
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 689 3116
imp 3117 89
imp 2962 3118
imp 3048 3119
all 3120
spec 3121 5 883
spec 3111 1 3122
mp 2695 3123 883
* 283 1117
s 3125
= 7 3126
imp 3127 89
all 3128
imp 3129 89
* 1 3126
+ 3131 5
= 782 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3130 3137
imp 3138 89
imp 3139 3102
imp 3090 3140
imp 3063 2962
imp 3048 3142
all 3143
spec 3144 5 883
spec 3141 1 3145
mp 2695 3146 883
mp 1962 3147 883
mp 2884 3124 3148
intro 3149
intro 3150
gen 3151
gen 3152
mp 3081 3086 3153
intro 3154
mp 3084 3085 3155
intro 3156
mp 2859 3077 3157
intro 3158
intro 3159
mp 2895 883 883
intro 3161
intro 3162
mp 2897 883 3163
intro 3164
dne 3165
mp 2895 3160 3166
intro 3167
intro 3086
intro 3169
mp 2897 883 3170
intro 3171
dne 3172
mp 2877 3168 3173
intro 3174
mp 2898 3175 883
mp 3076 883 3176
intro 3177
gen 3178
mp 2900 3031 3179
intro 3180
dne 3181
mp 2862 883 3182
intro 3183
gen 3184
mp 2714 2832 3185
intro 3186
dne 3187
intro 3188
mp 2666 883 883
intro 3190
intro 3191
mp 2668 883 3192
intro 3193
dne 3194
mp 2666 3189 3195
intro 3196
mp 2660 883 883
intro 3198
intro 3199
mp 2668 883 3200
intro 3201
dne 3202
mp 2660 3197 3203
intro 3204
mp 2669 883 883
intro 3206
intro 3207
mp 2671 883 3208
intro 3209
dne 3210
mp 2669 3205 3211
intro 3212
mp 229 883 883
intro 3214
intro 3215
mp 2671 883 3216
intro 3217
dne 3218
mp 229 3213 3219
intro 3220
mp 2672 3221 883
mp 2708 883 3222
intro 3223
gen 3224
mp 2674 2691 3225
intro 3226
dne 3227
gen 3228
gen 3229
gen 3230
gen 3231
mp 716 2657 3232
intro 3233
= 169 127
imp 3235 89
all 3236
imp 3237 89
imp 699 2891
imp 3238 3239
all 3240
all 3241
imp 3242 89
all 3243
imp 3244 89
imp 264 3245
all 3246
= 25 17
imp 3248 89
all 3249
imp 3250 89
spec 3246 5 883
spec 92 5 883
mp 3251 3252 3253
intro 3254
= 169 561
imp 3256 89
all 3257
imp 3258 89
imp 3259 3239
all 3260
all 3261
imp 3262 89
all 3263
imp 3264 89
imp 423 3265
imp 3246 3266
all 3267
= 2 17
imp 3269 89
all 3270
imp 3271 89
= 169 0
imp 3273 89
all 3274
imp 3275 89
imp 3276 651
all 3277
all 3278
imp 3279 89
all 3280
imp 3281 89
imp 3272 3282
ind 3246
= 0 318
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 307 3289
imp 3290 89
imp 1135 3291
imp 3276 3292
all 3293
all 3294
spec 3280 0 883
= 169 17
imp 3297 89
all 3298
imp 3299 89
spec 181 5 883
= 665 0
imp 3302 89
all 3303
imp 3304 89
= 665 5
imp 3306 89
all 3307
imp 3308 89
imp 97 3309
imp 3305 3310
= 562 17
imp 3312 89
all 3313
imp 3314 89
imp 108 2020
imp 3315 3316
all 3317
spec 125 6 883
spec 3318 0 3319
spec 3311 5 3320
mp 3276 3321 883
spec 97 5 883
mp 3272 3322 3323
mp 3300 3301 3324
intro 3325
dne 3326
intro 3327
intro 3328
gen 3329
gen 3330
mp 3295 3296 3331
intro 3332
intro 3333
mp 3283 3284 3334
mp 264 883 883
= 169 563
imp 3337 89
all 3338
imp 3339 89
imp 1962 535
imp 3340 3341
all 3342
all 3343
imp 3344 89
all 3345
imp 3346 89
= 519 3095
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3094 3352
imp 3353 89
imp 3354 89
all 3355
imp 699 89
all 3357
imp 3358 89
= 1117 318
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 307 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
all 3369
spec 335 364 883
spec 3370 127 3371
spec 3359 5 3372
= 169 887
imp 3374 89
all 3375
imp 3376 89
imp 2761 2969
imp 3377 3378
all 3379
all 3380
imp 3381 89
all 3382
imp 3383 89
= 5 1651
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 1649 3389
imp 3390 89
imp 3118 2969
imp 683 3392
all 3393
all 3394
imp 3395 89
imp 3391 3396
imp 3397 89
imp 3398 89
all 3399
= 216 364
imp 3401 89
all 3402
imp 3403 89
= 59 512
imp 3405 89
all 3406
imp 3407 89
imp 2723 3408
imp 229 3409
all 3410
= 5 1766
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 1764 3416
imp 3417 89
= 512 1955
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 1953 3423
imp 3424 89
= 112 1955
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 1953 3430
imp 3431 89
imp 3425 3432
imp 2695 3433
all 3434
all 3435
imp 3436 89
imp 3418 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 2723 3442
imp 3411 3443
imp 3404 3444
= 216 512
imp 3446 89
all 3447
imp 3448 89
= 59 519
imp 3450 89
all 3451
imp 3452 89
imp 264 3453
imp 229 3454
all 3455
= 5 1606
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 1604 3461
imp 3462 89
= 519 2754
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 2752 3468
imp 3469 89
= 112 2754
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 2752 3475
imp 3476 89
imp 3470 3477
imp 511 3478
all 3479
all 3480
imp 3481 89
imp 3463 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 2907 3487
imp 3456 3488
imp 3449 3489
all 3490
= 690 521
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 518 3496
imp 3497 89
imp 3498 535
imp 511 3499
all 3500
all 3501
imp 3502 89
imp 507 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 264 3508
imp 500 3509
imp 493 3510
all 3511
all 3512
spec 551 5 883
spec 3513 112 3514
spec 3491 17 3515
spec 3445 1 3516
mp 359 3517 883
= 8 519
imp 3519 89
all 3520
imp 3521 89
imp 3522 3408
imp 229 3523
spec 3524 1 883
mp 229 3525 883
= 128 512
imp 3527 89
all 3528
imp 3529 89
= 25 364
imp 3531 89
all 3532
imp 3533 89
imp 2719 108
imp 3534 3535
spec 125 1 883
spec 124 112 3537
spec 3536 364 3538
mp 363 3539 883
mp 3530 3540 883
mp 2907 3526 3541
intro 3542
intro 3543
gen 3544
mp 371 3518 3545
= 2742 127
imp 3547 89
all 3548
imp 3549 89
= 25 690
imp 3551 89
all 3552
imp 3553 89
imp 2777 108
imp 3554 3555
spec 124 512 3537
spec 3556 112 3557
imp 1929 2088
= 8 1117
imp 3560 89
all 3561
imp 3562 89
imp 1962 3563
all 3564
= 782 318
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 307 3570
imp 3571 89
= 8 782
imp 3573 89
all 3574
imp 3575 89
imp 3572 3576
all 3577
all 3578
spec 556 512 883
spec 3579 364 3580
spec 3565 17 3581
spec 3559 1 3582
mp 3354 3583 883
mp 3522 3558 3584
mp 3550 3585 883
mp 363 3546 3586
= 169 904
imp 3588 89
all 3589
imp 3590 89
imp 3063 3432
imp 3591 3592
all 3593
all 3594
imp 3595 89
all 3596
imp 3597 89
spec 3596 1 883
= 5 364
imp 3600 89
= 665 519
imp 3602 89
all 3603
imp 3604 89
* 283 690
s 3606
= 7 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 5
= 512 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
= 127 3613
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3611 3625
imp 3626 89
imp 3620 3627
imp 3605 3628
= 364 2754
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 2752 3634
imp 3635 89
imp 3470 3636
imp 2849 3637
all 3638
spec 3639 5 883
spec 3629 1 3640
mp 683 3641 883
* 283 782
s 3643
= 7 3644
imp 3645 89
all 3646
imp 3647 89
* 1 3644
+ 3649 5
= 1678 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3648 3655
imp 3656 89
imp 3657 3620
imp 3605 3658
* 168 1678
s 3660
= 7 3661
imp 3662 89
all 3663
imp 3664 89
* 1 3661
+ 3666 5
= 1789 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3665 3672
imp 3673 89
imp 3674 3470
imp 2849 3675
all 3676
spec 3677 5 883
spec 3659 1 3678
mp 683 3679 883
mp 2761 3680 883
mp 3118 3642 3681
intro 3682
= 25 512
imp 3684 89
all 3685
imp 3686 89
= 17 1
imp 3688 89
imp 3689 3309
imp 121 3690
spec 210 5 883
spec 3691 364 3692
= 665 6
imp 3694 89
all 3695
imp 3696 89
imp 3697 121
spec 252 5 883
spec 3698 364 3699
mp 3377 3700 883
mp 3687 3693 3701
mp 3601 3702 883
mp 683 3683 3703
mp 2969 883 3704
intro 3705
* 6 690
s 3707
= 169 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 17
= 127 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
= 1 17
refl 5
law 3723
subst 3722 5 364 883 3724
* 887 1117
s 3726
= 7 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 5
= 782 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
* 904 690
s 3741
= 7 3742
imp 3743 89
all 3744
imp 3745 89
* 1 3742
+ 3747 5
= 127 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3746 3753
imp 3754 89
= 562 3727
imp 3756 89
all 3757
imp 3758 89
+ 3732 127
= 782 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3759 3765
imp 3766 89
* 904 782
s 3768
= 2833 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 364
= 1678 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
= 7 3769
imp 3783 89
all 3784
imp 3785 89
+ 3774 5
= 1678 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
= 127 1
imp 3794 3795
imp 3782 3796
* 1020 1678
s 3798
= 169 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 17
= 1789 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
= 7 3799
imp 3813 89
all 3814
imp 3815 89
+ 3804 5
= 1789 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
imp 3824 104
imp 3812 3825
all 3826
* 283 1789
s 3828
= 169 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 17
= 2287 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
= 7 3829
imp 3843 89
all 3844
imp 3845 89
+ 3834 5
= 2287 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
imp 3854 104
imp 3842 3855
all 3856
all 3857
v n14
= 3859 462
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 460 3864
imp 3865 89
= 3859 617
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 616 3871
imp 3872 89
imp 3873 104
imp 3866 3874
all 3875
all 3876
all 3877
spec 630 1117 883
spec 3878 690 3879
spec 3858 364 3880
spec 3827 112 3881
spec 3797 1 3882
mp 3767 3883 883
mp 3740 3884 883
subst 3755 112 1 3885 883
intro 3886
* 6 782
s 3888
= 169 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 17
= 1678 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
= 1 512
refl 364
law 3904
subst 3903 364 5 3725 3905
subst 3902 5 364 3906 883
mp 3740 3887 3907
subst 3721 364 5 3725 3908
mp 2969 883 3909
intro 3910
mp 3601 3706 3911
intro 3912
dne 3913
intro 3914
intro 3915
gen 3916
gen 3917
mp 3381 3599 3918
intro 3919
intro 3920
mp 3395 883 883
intro 3922
intro 3923
mp 3397 883 3924
intro 3925
dne 3926
mp 3395 3921 3927
intro 3928
mp 3391 883 883
intro 3930
intro 3931
mp 3397 883 3932
intro 3933
dne 3934
mp 3391 3929 3935
intro 3936
mp 3398 3937 883
mp 3598 883 3938
intro 3939
gen 3940
mp 3400 3587 3941
intro 3942
dne 3943
mp 3384 883 3944
intro 3945
gen 3946
mp 3356 3373 3947
intro 3948
dne 3949
mp 3347 883 3950
intro 3951
gen 3952
mp 3244 3336 3953
intro 3954
dne 3955
intro 3956
= 25 168
imp 3958 89
all 3959
imp 3960 89
imp 186 108
imp 3961 3962
spec 124 193 3537
spec 3963 17 3964
spec 102 1 883
mp 102 3965 3966
mp 423 3967 883
mp 264 3957 3968
intro 3969
intro 3970
gen 3971
mp 3268 3335 3972
mp 3247 3255 3973
intro 3974
intro 3975
intro 3976
gen 3977
gen 3978
gen 3979
gen 3980
mp 664 3234 3981
intro 3982
+ 470 5
= 3984 364
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 616 3989
imp 3990 89
+ 470 17
= 3992 364
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 460 3997
imp 3998 89
* 1645 1
+ 4000 112
= 4001 512
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 1873 4006
imp 4007 89
+ 4000 5
= 4009 512
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 1933 4014
imp 4015 89
imp 4016 3688
imp 4008 4017
* 1760 1
+ 4019 17
= 4020 519
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 1764 4025
imp 4026 89
= 7 1760
imp 4028 89
all 4029
imp 4030 89
+ 4019 5
= 4032 519
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 4031 4037
imp 4038 89
imp 4039 104
imp 4027 4040
all 4041
= 587 690
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 586 4047
imp 4048 89
= 289 690
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 287 4054
imp 4055 89
imp 4056 104
imp 4049 4057
all 4058
all 4059
spec 606 127 883
spec 4060 302 4061
spec 4042 5 4062
spec 4018 1 4063
imp 1941 4016
* 514 1
+ 4066 5
= 4067 519
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 518 4072
imp 4073 89
imp 528 4074
all 4075
= 690 318
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 307 4081
imp 4082 89
= 309 690
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 307 4088
imp 4089 89
imp 4083 4090
all 4091
all 4092
spec 611 127 883
spec 4093 112 4094
spec 4076 17 4095
spec 4065 5 4096
mp 469 4097 883
mp 3999 4064 4098
spec 4065 1 4096
mp 624 4100 883
mp 3991 4099 4101
intro 4102
intro 4103
gen 4104
gen 4105
gen 4106
gen 4107
gen 4108
mp 631 3983 4109
intro 4110
mp 307 883 883
intro 4112
intro 4113
mp 324 883 4114
intro 4115
dne 4116
mp 307 883 4117
mp 322 883 883
intro 4119
intro 4120
mp 324 883 4121
intro 4122
dne 4123
spec 3994 1 883
* 428 5
+ 4126 17
= 4127 1
= 1 364
refl 127
law 4130
subst 4129 127 318 883 4131
= 4127 42
= 470 461
spec 66 303 883
spec 4134 1 4135
refl 309
law 4137
subst 4133 308 317 4136 4138
subst 4128 318 127 4132 4139
mp 310 4125 4140
intro 4141
mp 3996 883 4142
intro 4143
gen 4144
mp 321 4124 4145
intro 4146
dne 4147
mp 313 4118 4148
intro 4149
intro 4150
gen 4151
gen 4152
gen 4153
gen 4154
mp 612 4111 4155
intro 4156
imp 573 89
all 4158
= 112 17
+ 568 17
= 569 4161
+ 1 127
= 4163 3023
= 127 112
imp 4164 4165
+ 1 364
= 4167 13
= 364 5
imp 4168 4169
all 4170
spec 46 112 883
spec 4171 17 4172
spec 4166 568 4173
* 563 17
+ 4175 127
= 4176 1
= 512 1
* 563 1
+ 4179 112
+ 4175 112
= 4180 4181
imp 264 3688
imp 121 4183
spec 214 5 883
spec 4184 1 4185
= 665 563
imp 4187 89
all 4188
imp 4189 89
= 562 887
imp 4191 89
all 4192
imp 4193 89
+ 734 112
= 4195 512
+ 4179 127
= 4197 512
imp 4198 204
imp 4196 4199
imp 4194 4200
= 2833 904
imp 4202 89
all 4203
imp 4204 89
+ 1659 127
= 4206 519
* 887 1
+ 4208 364
= 4209 519
imp 4210 204
imp 4207 4211
imp 4205 4212
all 4213
= 3032 1020
imp 4215 89
all 4216
imp 4217 89
+ 1774 364
= 4219 690
* 904 1
+ 4221 17
= 4222 690
imp 4223 204
imp 4220 4224
imp 4218 4225
all 4226
all 4227
= 562 1118
imp 4229 89
all 4230
imp 4231 89
* 1020 5
+ 4233 112
= 4234 1117
* 1020 1
+ 4236 17
= 4237 1117
imp 4238 204
imp 4235 4239
imp 4232 4240
all 4241
all 4242
all 4243
= 569 782
= 572 782
imp 4246 204
imp 4245 4247
imp 567 4248
all 4249
all 4250
all 4251
all 4252
spec 581 364 883
spec 4253 127 4254
spec 4244 17 4255
spec 4228 112 4256
spec 4214 1 4257
spec 4201 5 4258
mp 4190 4259 883
mp 573 4260 883
mp 570 4261 883
mp 108 4186 4262
= 2833 887
imp 4264 89
all 4265
imp 4266 89
= 4176 512
= 4180 512
imp 4269 264
imp 4268 4270
imp 4267 4271
= 3032 904
imp 4273 89
all 4274
imp 4275 89
+ 1659 364
= 4277 519
+ 4208 127
= 4279 519
imp 4280 204
imp 4278 4281
imp 4276 4282
all 4283
= 2371 1020
imp 4285 89
all 4286
imp 4287 89
+ 1774 512
= 4289 690
imp 4290 4224
imp 4288 4291
all 4292
all 4293
spec 4244 112 4255
spec 4294 17 4295
spec 4284 5 4296
spec 4272 1 4297
mp 567 4298 883
mp 570 4299 883
mp 573 4300 883
mp 204 4263 4301
subst 3722 5 1 4302 3724
subst 2139 1 5 4303 2141
refl 4161
law 4305
subst 4182 5 1 4304 4306
= 1 4195
refl 572
law 4309
subst 4308 572 364 883 4310
subst 4178 572 4161 4307 4311
subst 4177 364 4161 4312 883
mp 4162 4174 4313
mp 4160 883 4314
intro 4315
gen 4316
mp 4159 883 4317
intro 4318
dne 4319
mp 37 883 4320
intro 4321
gen 4322
mp 590 883 4323
intro 4324
dne 4325
intro 4326
mp 598 883 883
intro 4328
intro 4329
mp 600 883 4330
intro 4331
dne 4332
mp 598 4327 4333
intro 4334
mp 287 883 883
intro 4336
intro 4337
mp 600 883 4338
intro 4339
dne 4340
mp 287 4335 4341
intro 4342
mp 601 4343 883
intro 4344
mp 591 883 883
intro 4346
intro 4347
mp 593 883 4348
intro 4349
dne 4350
mp 591 4345 4351
intro 4352
mp 586 883 883
intro 4354
intro 4355
mp 593 883 4356
intro 4357
dne 4358
mp 586 4353 4359
intro 4360
mp 594 4361 883
intro 4362
intro 4363
gen 4364
gen 4365
gen 4366
gen 4367
mp 607 4157 4368
intro 4369
s 4176
+ 4371 1
= 4372 4176
imp 4373 89
all 4374
imp 4375 89
spec 181 569 883
+ 4195 1
= 4378 4176
imp 4379 89
all 4380
imp 4381 89
= 4372 4195
imp 4383 89
all 4384
imp 4385 89
* 887 112
+ 4387 364
s 4388
+ 4389 1
* 887 17
+ 4391 127
= 4390 4392
imp 4393 89
all 4394
imp 4395 89
+ 4392 1
= 4397 5
imp 4398 89
all 4399
imp 4400 89
= 4390 5
imp 4402 89
all 4403
imp 4404 89
imp 4401 4405
imp 4396 4406
* 904 127
+ 4408 512
s 4409
+ 4410 1
= 4411 17
imp 4412 89
all 4413
imp 4414 89
= 4411 5
imp 4416 89
all 4417
imp 4418 89
imp 108 4419
imp 4415 4420
all 4421
s 569
spec 125 4423 883
spec 4422 572 4424
spec 4407 569 4425
+ 4175 563
+ 4427 1
= 4428 4195
imp 4429 89
all 4430
imp 4431 89
= 4372 4427
imp 4433 89
all 4434
imp 4435 89
+ 4387 887
= 4390 4437
imp 4438 89
all 4439
imp 4440 89
+ 4437 1
= 4442 5
imp 4443 89
all 4444
imp 4445 89
imp 4446 4405
imp 4441 4447
+ 568 561
spec 4422 4449 4424
spec 4448 572 4450
+ 4175 561
+ 4452 1
= 4453 4427
imp 4454 89
all 4455
imp 4456 89
= 4372 4452
imp 4458 89
all 4459
imp 4460 89
+ 4387 563
= 4390 4462
imp 4463 89
all 4464
imp 4465 89
+ 4462 1
= 4467 5
imp 4468 89
all 4469
imp 4470 89
imp 4471 4405
imp 4466 4472
+ 568 283
spec 4422 4474 4424
spec 4473 4449 4475
= 4423 4474
= 4371 1
imp 4478 4405
spec 110 4423 883
spec 4479 4474 4480
= 1 4452
addS 568 112
law 4483
refl 4474
law 4485
subst 4482 4474 4423 4484 4486
mp 4477 4481 4487
mp 4461 4476 4488
+ 4175 1
= 4490 4175
imp 4491 89
all 4492
imp 4493 89
+ 4387 1
= 4495 4387
imp 4496 89
all 4497
imp 4498 89
= 2833 5
imp 4500 89
all 4501
imp 4502 89
+ 4387 5
= 4467 4504
imp 4505 89
all 4506
imp 4507 89
imp 4503 4508
imp 4499 4509
+ 4408 1
= 4511 4408
imp 4512 89
all 4513
imp 4514 89
+ 4408 17
+ 4516 1
+ 4408 5
= 4517 4518
imp 4519 89
all 4520
imp 4521 89
imp 108 4522
imp 4515 4523
all 4524
* 1020 364
+ 4526 1
= 4527 112
imp 4528 89
all 4529
imp 4530 89
+ 4526 17
+ 4532 1
= 4533 135
imp 4534 89
all 4535
imp 4536 89
imp 108 4537
imp 4531 4538
all 4539
all 4540
spec 144 568 883
spec 4541 568 4542
spec 4525 283 4543
spec 4510 561 4544
spec 92 568 883
mp 4494 4545 4546
mp 567 4547 883
mp 4457 4489 4548
mp 4436 4451 4549
+ 734 1
= 4551 4195
imp 4552 89
all 4553
imp 4554 89
= 4428 734
imp 4556 89
all 4557
imp 4558 89
= 4442 4391
imp 4560 89
all 4561
imp 4562 89
+ 4391 1
= 4564 5
imp 4565 89
all 4566
imp 4567 89
imp 4568 4446
imp 4563 4569
+ 4408 904
+ 4571 1
= 4572 17
imp 4573 89
all 4574
imp 4575 89
= 4572 5
imp 4577 89
all 4578
imp 4579 89
imp 108 4580
imp 4576 4581
all 4582
spec 125 4449 883
spec 4583 571 4584
spec 4570 572 4585
* 563 168
+ 4587 1
= 4588 734
imp 4589 89
all 4590
imp 4591 89
= 4428 4587
imp 4593 89
all 4594
imp 4595 89
* 887 283
= 4442 4597
imp 4598 89
all 4599
imp 4600 89
+ 4597 1
= 4602 5
imp 4603 89
all 4604
imp 4605 89
imp 4606 4446
imp 4601 4607
* 561 6
spec 4583 4609 4584
spec 4608 571 4610
= 4449 4609
= 4427 1
imp 4613 4446
spec 110 4449 883
spec 4614 4609 4615
= 1 4587
mulS 561 5
law 4618
refl 4609
law 4620
subst 4617 4609 4449 4619 4621
mp 4612 4616 4622
mp 4596 4611 4623
= 2833 563
imp 4625 89
all 4626
imp 4627 89
= 3032 887
imp 4629 89
all 4630
imp 4631 89
= 4602 1659
imp 4633 89
all 4634
imp 4635 89
imp 3309 4636
imp 4632 4637
= 2371 904
imp 4639 89
all 4640
imp 4641 89
* 904 17
+ 4643 1
= 4644 1774
imp 4645 89
all 4646
imp 4647 89
imp 108 4648
imp 4642 4649
all 4650
= 2143 112
imp 4652 89
all 4653
imp 4654 89
+ 2372 1
= 4656 148
imp 4657 89
all 4658
imp 4659 89
imp 108 4660
imp 4655 4661
all 4662
all 4663
spec 157 561 883
spec 4664 561 4665
spec 4651 6 4666
spec 4638 1 4667
spec 92 561 883
mp 4628 4668 4669
mp 186 4670 883
mp 4592 4624 4671
mp 4559 4586 4672
= 572 572
spec 4553 17 883
mp 4674 4675 4310
intro 4676
mp 4555 4673 4677
mp 4432 4550 4678
mp 4386 4426 4679
= 572 569
= 4195 1
imp 4682 4401
spec 110 572 883
spec 4683 569 4684
= 1 4176
refl 569
law 4687
subst 4686 569 364 883 4688
subst 4682 364 569 4689 883
mp 4681 4685 4690
mp 4382 4680 4691
mp 4376 4377 4692
intro 4693
imp 204 89
spec 559 1 883
spec 558 5 4696
mp 4695 4697 883
mp 186 4694 4698
intro 4699
dne 4700
intro 4701
intro 4702
intro 4703
gen 4704
gen 4705
gen 4706
gen 4707
gen 4708
gen 4709
mp 582 4370 4710
intro 4711
imp 2139 89
spec 209 5 2089
imp 272 264
spec 206 5 883
spec 4715 1 4716
mp 200 4717 883
mp 204 4714 4718
imp 3688 121
spec 110 5 883
spec 4720 1 4721
subst 2139 1 5 883 2141
mp 104 4722 4723
mp 108 883 4724
intro 4725
mp 4713 4719 4726
intro 4727
gen 4728
gen 4729
mp 560 4712 4730
intro 4731
+ 5 317
= 4733 127
spec 3532 317 883
* 5 428
+ 17 4736
= 4737 1
= 25 42
spec 15 5 883
spec 4739 317 4740
subst 4738 318 127 4132 4741
mp 4734 4735 4742
intro 4743
mp 3534 883 4744
intro 4745
gen 4746
mp 321 4124 4747
intro 4748
dne 4749
intro 4750
gen 4751
gen 4752
gen 4753
gen 4754
mp 557 4732 4755
intro 4756
= 7 127
imp 4758 89
all 4759
imp 4760 89
* 6 364
s 4762
* 4763 1
* 1645 17
s 4765
= 4764 4766
imp 4767 89
all 4768
imp 4769 89
imp 4761 4770
all 4771
imp 4772 89
all 4773
imp 204 368
imp 229 4775
all 4776
* 6 512
s 4778
* 4779 1
* 1555 17
s 4781
= 4780 4782
imp 4783 89
all 4784
imp 4785 89
imp 423 4786
all 4787
imp 4788 89
all 4789
imp 4790 89
imp 4777 4791
imp 359 4792
spec 442 17 883
spec 4793 5 4794
mp 493 4795 883
mp 500 4796 883
= 5 1874
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 1873 4802
imp 4803 89
imp 699 2969
imp 683 4805
all 4806
all 4807
imp 4808 89
imp 4804 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
s 4126
* 427 364
+ 4816 17
* 4815 4817
+ 364 4818
= 4819 462
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 460 4824
imp 4825 89
* 1760 112
s 4827
* 1759 519
+ 4829 127
* 4828 4830
+ 519 4831
= 4832 521
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 518 4837
imp 4838 89
imp 528 4839
imp 511 4840
all 4841
all 4842
imp 4843 89
imp 4826 4844
imp 4845 89
s 308
* 302 127
+ 4848 5
* 4847 4849
+ 127 4850
spec 4812 4851 883
= 25 427
imp 4853 89
all 4854
imp 4855 89
imp 121 3697
spec 175 5 883
spec 4857 302 4858
= 128 427
imp 4860 89
all 4861
imp 4862 89
= 25 127
imp 4864 89
all 4865
imp 4866 89
= 113 364
imp 4868 89
all 4869
imp 4870 89
imp 2719 121
imp 4871 4872
= 128 17
imp 4874 89
all 4875
imp 4876 89
imp 108 635
imp 4877 4878
all 4879
spec 125 5 883
spec 4880 112 4881
spec 4873 302 4882
mp 4867 4883 883
+ 1509 1
= 4885 427
imp 4886 89
all 4887
imp 4888 89
= 128 1509
imp 4890 89
all 4891
imp 4892 89
* 51 364
= 2715 4894
imp 4895 89
all 4896
imp 4897 89
+ 4894 1
= 4899 5
imp 4900 89
all 4901
imp 4902 89
imp 4903 2719
imp 4898 4904
= 2727 17
imp 4906 89
all 4907
imp 4908 89
imp 108 2731
imp 4909 4910
all 4911
spec 125 112 883
spec 4912 1486 4913
spec 4905 302 4914
= 112 1486
imp 3795 2719
spec 110 112 883
spec 4917 1486 4918
= 1 1509
spec 56 112 883
refl 1486
law 4922
subst 4920 1486 112 4921 4923
mp 4916 4919 4924
mp 4893 4915 4925
= 128 127
imp 4927 89
all 4928
imp 4929 89
= 216 283
imp 4931 89
all 4932
imp 4933 89
= 216 561
imp 4935 89
all 4936
imp 4937 89
= 4899 568
imp 4939 89
all 4940
imp 4941 89
imp 2719 4942
imp 4938 4943
= 216 563
imp 4945 89
all 4946
imp 4947 89
+ 1524 1
= 4949 734
imp 4950 89
all 4951
imp 4952 89
imp 108 4953
imp 4948 4954
all 4955
= 4949 148
imp 4957 89
all 4958
imp 4959 89
imp 108 4960
imp 493 4961
all 4962
all 4963
spec 157 51 883
spec 4964 168 4965
spec 4956 112 4966
spec 4944 112 4967
spec 220 17 883
mp 4934 4968 4969
spec 92 112 883
mp 4930 4970 4971
mp 4889 4926 4972
mp 4863 4884 4973
mp 4856 4859 4974
mp 460 883 4975
* 1 4849
+ 4977 127
* 4978 303
+ 4979 5
= 4851 4980
spec 4821 4978 883
s 470
* 4983 4817
+ 364 4984
* 1 4817
+ 4986 364
* 4987 428
+ 4988 17
= 4985 4989
s 4000
* 1644 512
+ 4992 5
* 4991 4993
+ 512 4994
* 1 4993
+ 4996 512
* 4997 1645
+ 4998 5
= 4995 4999
all 5000
s 4019
* 1759 17
+ 5003 5
* 5002 5004
+ 17 5005
* 1 5004
+ 5007 17
* 5008 1760
+ 5009 5
= 5006 5010
all 5011
all 5012
spec 455 302 883
spec 5013 127 5014
spec 5001 5 5015
spec 4990 1 5016
mp 4981 4982 5017
intro 5018
mp 4823 4976 5019
intro 5020
mp 4826 883 5021
= 4066 4831
imp 5023 89
all 5024
imp 5025 89
* 1600 1
= 5027 5
imp 5028 89
all 5029
imp 5030 89
+ 690 5
= 5032 1606
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 1604 5037
imp 5038 89
imp 5031 5039
imp 1613 5040
+ 4992 112
* 4766 5042
* 561 690
s 5044
= 169 5045
imp 5046 89
all 5047
imp 5048 89
* 1 5045
+ 5050 17
= 1117 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5049 5056
imp 5057 89
* 5045 1
= 5059 5
imp 5060 89
all 5061
imp 5062 89
+ 1117 5
= 5064 5051
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5049 5069
imp 5070 89
imp 5063 5071
imp 5058 5072
all 5073
= 169 3126
imp 5075 89
all 5076
imp 5077 89
+ 3131 17
= 782 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5078 5084
imp 5085 89
* 3126 1
= 5087 5
imp 5088 89
all 5089
imp 5090 89
+ 782 5
= 5092 5079
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5078 5097
imp 5098 89
imp 5091 5099
imp 5086 5100
all 5101
all 5102
= 1678 462
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 460 5108
imp 5109 89
+ 1678 5
= 5111 462
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 460 5116
imp 5117 89
imp 474 5118
imp 5110 5119
all 5120
all 5121
all 5122
spec 488 512 883
spec 5123 364 5124
spec 5103 5 5125
spec 5074 1 5126
spec 5041 5043 5127
mp 528 5128 883
= 4066 4828
imp 5130 89
all 5131
imp 5132 89
* 887 519
s 5134
* 5135 127
s 5136
= 5027 5137
imp 5138 89
all 5139
imp 5140 89
* 5137 5
= 5027 5142
imp 5143 89
all 5144
imp 5145 89
imp 5141 5146
= 5059 17
imp 5148 89
all 5149
imp 5150 89
= 5059 69
imp 5152 89
all 5153
imp 5154 89
imp 5151 5155
all 5156
spec 249 4763 883
spec 5157 4766 5158
spec 5147 5042 5159
* 6 519
s 5161
* 5162 1
= 5163 5137
imp 5164 89
all 5165
imp 5166 89
imp 752 5167
spec 5168 5 883
mp 511 5169 883
mp 5133 5160 5170
mp 5026 5129 5171
intro 5172
intro 5173
gen 5174
gen 5175
mp 4843 5022 5176
intro 5177
mp 4846 4852 5178
intro 5179
mp 4814 883 5180
intro 5181
gen 5182
mp 4774 4797 5183
intro 5184
dne 5185
intro 5186
intro 5187
intro 5188
gen 5189
gen 5190
gen 5191
gen 5192
mp 552 4757 5193
intro 5194
mp 460 883 883
intro 5196
intro 5197
mp 468 883 5198
intro 5199
dne 5200
mp 460 883 5201
mp 466 883 883
intro 5203
intro 5204
mp 468 883 5205
intro 5206
dne 5207
+ 512 17
= 5209 1874
imp 5210 89
all 5211
imp 5212 89
= 4000 17
imp 5214 89
all 5215
+ 519 112
+ 1765 127
= 5217 5218
imp 5219 89
all 5220
imp 5221 89
* 8 1645
+ 5223 112
= 5209 5224
spec 5220 8 883
* 18 1760
+ 5227 127
= 3023 5228
* 5 1645
+ 5230 112
refl 512
law 5232
subst 1548 512 5231 883 5233
* 17 1760
+ 5235 127
+ 5236 1
= 5237 5228
= 1 112
* 1760 5
= 1 5240
refl 4000
law 5242
subst 5241 4000 17 883 5243
refl 17
law 5245
subst 5239 17 4000 5244 5246
+ 5236 5240
= 5248 1
* 127 364
* 1 5250
* 1 364
* 5 5250
* 5 364
+ 5254 112
+ 5253 5255
+ 5 5256
+ 5252 5257
+ 5251 5258
+ 1 5259
= 1 5228
= 5228 1
+ 5253 5254
+ 5 5263
+ 5252 5264
+ 5251 5265
+ 1 5266
+ 5267 112
* 364 512
* 5 5269
* 5 512
* 17 5269
* 17 512
+ 5272 5273
+ 17 5274
+ 5271 5275
+ 5270 5276
+ 5 5277
+ 5278 127
= 5279 1
+ 5266 112
+ 1 5281
+ 5277 127
+ 5 5283
= 5284 8
= 5283 1
+ 5265 112
+ 5251 5287
+ 5276 127
+ 5270 5289
+ 5270 1
= 5290 5291
= 5289 1
+ 5264 112
+ 5252 5294
+ 5275 127
+ 5271 5296
+ 5271 1
= 5297 5298
= 5296 1
+ 5263 112
+ 5 5301
+ 5274 127
+ 17 5303
= 5304 25
+ 5274 1
+ 5273 1
+ 5272 5307
= 5306 5308
* 512 519
* 112 5310
+ 5311 5
+ 5312 1
+ 5311 8
= 5313 5314
all 5315
spec 23 5253 883
spec 5316 5254 5317
spec 5309 112 5318
refl 5302
law 5320
subst 5305 5301 5256 5319 5321
+ 5275 1
+ 17 5306
= 5323 5324
+ 112 8
= 159 5326
all 5327
spec 23 5 883
spec 5328 5263 5329
spec 5325 112 5330
subst 5300 5302 5257 5322 5331
refl 5295
law 5333
subst 5299 5294 5257 5332 5334
+ 5276 1
+ 5271 5323
= 5336 5337
* 17 519
+ 5339 5
+ 5340 1
+ 5339 8
= 5341 5342
all 5343
spec 23 5252 883
spec 5344 5264 5345
spec 5338 112 5346
subst 5293 5295 5258 5335 5347
refl 5288
law 5349
subst 5292 5287 5258 5348 5350
+ 5277 1
+ 5270 5336
= 5352 5353
* 17 5310
+ 5355 5
+ 5356 1
+ 5355 8
= 5357 5358
all 5359
spec 23 5251 883
spec 5360 5265 5361
spec 5354 112 5362
subst 5286 5288 5259 5351 5363
refl 5282
law 5365
subst 5285 5281 5259 5364 5366
+ 5278 1
+ 5 5352
= 5368 5369
spec 23 1 883
spec 22 5266 5371
spec 5370 112 5372
subst 5280 5282 5260 5367 5373
= 5228 4163
= 5227 1
+ 5250 364
+ 51 5377
* 13 5378
+ 5269 512
+ 51 5380
* 799 5381
= 5382 1
+ 5251 5252
+ 1 5384
+ 5385 5264
+ 5270 5271
+ 5 5387
+ 5388 5275
= 5389 1
+ 5384 5264
+ 1 5391
+ 5387 5275
+ 5 5393
= 5394 8
+ 5387 1
+ 5270 5298
= 5396 5397
spec 5360 5252 5361
spec 5398 5264 5399
refl 5392
law 5401
subst 5395 5391 5266 5400 5402
+ 5388 1
+ 5 5396
= 5404 5405
spec 22 5384 5371
spec 5406 5264 5407
subst 5390 5392 5267 5403 5408
* 1 5378
* 5 5378
+ 5410 5411
* 5 5381
* 17 5381
+ 5413 5414
= 5415 1
+ 5385 5411
+ 5388 5414
= 5418 5404
= 5414 1
* 5 51
* 5 5377
+ 5421 5422
* 17 51
* 17 5380
+ 5424 5425
= 5426 1
+ 5 5422
+ 17 5425
= 5429 25
+ 5269 1
* 17 5431
+ 5272 70
= 5432 5433
* 112 8
+ 148 238
= 5435 5436
all 5437
spec 74 5 883
spec 5438 5250 5439
spec 5434 364 5440
refl 5428
law 5442
subst 5430 5422 5263 5441 5443
+ 1 5425
= 5426 5445
spec 53 5 883
refl 5423
law 5448
subst 5446 5421 5 5447 5449
subst 5427 5428 5264 5444 5450
* 17 216
+ 5424 70
= 5452 5453
spec 5438 51 5439
spec 5454 5377 5455
subst 5420 5423 5264 5451 5456
refl 5417
law 5458
subst 5419 5411 5264 5457 5459
+ 1 5414
= 5415 5461
= 5413 1
* 1 5377
+ 52 5464
* 5 5380
+ 5421 5466
= 5467 1
+ 1 5464
+ 5 5466
= 5470 8
* 5 5431
+ 5270 59
= 5472 5473
spec 74 1 883
spec 73 5250 5475
spec 5474 364 5476
refl 5469
law 5478
subst 5471 5464 5384 5477 5479
+ 1 5466
= 5467 5481
spec 53 1 883
refl 5465
law 5484
subst 5482 52 1 5483 5485
subst 5468 5469 5385 5480 5486
* 5 216
+ 5421 59
= 5488 5489
spec 73 51 5475
spec 5490 5377 5491
subst 5463 5465 5385 5487 5492
refl 5412
law 5494
subst 5462 5410 5385 5493 5495
subst 5416 5417 5386 5460 5496
* 799 1
+ 59 70
= 5498 5499
spec 80 1 883
spec 79 5 5501
spec 5500 5378 5502
subst 5383 5412 5386 5497 5503
subst 5383 5386 5267 5409 5504
* 13 1645
* 799 1760
= 5507 5498
= 1760 1
+ 5377 51
+ 5380 51
= 5511 1
+ 51 364
+ 5250 5513
+ 5269 216
+ 51 5431
= 5515 5516
+ 5310 8
+ 5310 1
+ 5 5519
= 5518 5520
all 5521
spec 34 5250 883
spec 5522 51 5523
spec 5517 364 5524
+ 364 51
+ 5250 5526
+ 512 51
+ 5269 5528
= 5529 5431
+ 1 512
= 2727 5531
spec 15 364 883
spec 5532 51 5533
refl 5527
law 5535
subst 5530 5526 5513 5534 5536
+ 5380 1
+ 5269 2727
= 5538 5539
+ 5310 5
+ 5541 1
= 5542 5518
all 5543
spec 23 5250 883
spec 5544 364 5545
spec 5540 51 5546
subst 5512 5527 5514 5537 5547
subst 5512 5514 5378 5525 5548
s 5377
= 1 5511
+ 5377 0
s 5552
+ 5380 0
s 5554
= 5555 193
add0 5377
law 5557
refl 5553
law 5559
subst 5556 5552 5377 5558 5560
addS 5377 0
law 5562
subst 5512 5553 5550 5561 5563
refl 5510
law 5565
subst 5551 5510 5550 5564 5566
= 1760 193
= 1759 1
+ 51 127
* 5570 364
* 5513 512
= 5572 1
+ 364 5250
spec 5532 5250 5533
+ 4894 5250
* 51 512
+ 5577 5269
+ 1 5269
= 5578 5579
spec 56 364 883
refl 5576
law 5582
subst 5580 4894 364 5581 5583
* 5513 1
* 364 1
+ 55 5586
= 5585 5587
+ 51 5
* 5589 1
+ 55 59
= 5590 5591
all 5592
spec 80 51 883
spec 5593 127 5594
spec 5588 364 5595
subst 5573 5576 5574 5584 5596
subst 5573 5574 5377 5575 5597
* 1 512
= 1759 5599
= 563 1
+ 127 51
= 2715 4167
spec 15 127 883
spec 5603 51 5604
= 1 5526
= 5526 1
+ 127 0
s 5608
+ 364 0
s 5610
= 5611 193
add0 127
law 5613
refl 5609
law 5615
subst 5612 5608 127 5614 5616
addS 127 0
law 5618
subst 5607 5609 561 5617 5619
refl 5602
law 5621
subst 5606 5602 561 5620 5622
subst 5601 5602 5570 5605 5623
refl 1644
law 5625
subst 5600 561 5570 5624 5626
subst 5569 5571 5377 5598 5627
refl 1645
law 5629
subst 5568 1644 5377 5628 5630
subst 5509 5550 5510 5567 5631
subst 5509 5510 5378 5549 5632
refl 5506
law 5634
subst 5508 1645 5378 5633 5635
= 5227 1765
spec 4739 1 4740
refl 5223
law 5639
subst 5637 8 13 5638 5640
subst 5376 5506 5379 5636 5641
subst 5376 5379 5267 5505 5642
refl 5224
law 5644
subst 5375 5223 5267 5643 5645
subst 5262 5268 5260 5374 5646
subst 5261 5224 5260 5647 5645
+ 5257 5385
+ 5273 127
+ 5272 5650
+ 17 5651
+ 5652 5388
= 5653 1
+ 5252 5256
+ 5251 5655
+ 1 5656
+ 5 5657
+ 5271 5651
+ 5270 5659
+ 5 5660
+ 17 5661
= 5662 1
+ 5 5656
+ 1 5664
+ 17 5660
+ 5 5666
= 5667 8
= 5666 1
+ 5 5655
+ 5251 5670
+ 17 5659
+ 5270 5672
= 5673 5291
+ 17 5298
+ 5271 25
= 5675 5676
+ 5 113
= 5326 5678
all 5679
spec 34 5 883
spec 5680 5252 5681
spec 5677 5256 5682
refl 5671
law 5684
subst 5674 5670 5258 5683 5685
+ 17 5291
+ 5270 25
= 5687 5688
spec 5680 5251 5681
spec 5689 5655 5690
subst 5669 5671 5259 5686 5691
refl 5665
law 5693
subst 5668 5664 5259 5692 5694
spec 5680 1 5681
spec 32 5656 5696
subst 5663 5665 5260 5695 5697
+ 5256 5385
+ 5 5699
+ 5651 5388
+ 17 5701
= 5702 25
= 5701 1
+ 5252 5255
+ 5251 5705
+ 1 5706
+ 5253 5707
+ 5271 5650
+ 5270 5709
+ 5 5710
+ 5272 5711
= 5712 1
+ 5253 5706
+ 1 5714
+ 5272 5710
+ 5 5716
= 5717 8
= 5716 1
+ 5253 5705
+ 5251 5720
+ 5272 5709
+ 5270 5722
= 5723 5291
+ 5272 5298
+ 5272 1
+ 5271 5726
= 5725 5727
+ 5311 1
+ 5 5729
= 5314 5730
all 5731
spec 34 5253 883
spec 5732 5252 5733
spec 5728 5255 5734
refl 5721
law 5736
subst 5724 5720 5655 5735 5737
+ 5272 5291
+ 5270 5726
= 5739 5740
spec 5732 5251 5733
spec 5741 5705 5742
subst 5719 5721 5656 5738 5743
refl 5715
law 5745
subst 5718 5714 5656 5744 5746
+ 5272 8
+ 5 5726
= 5748 5749
spec 5732 1 5733
spec 5750 5706 5751
subst 5713 5715 5657 5747 5752
+ 5255 5385
+ 5253 5754
+ 5650 5388
+ 5272 5756
= 5757 5726
= 5756 1
+ 5252 112
+ 5251 5760
+ 1 5761
+ 5254 5762
+ 5271 127
+ 5270 5764
+ 5 5765
+ 5273 5766
= 5767 1
+ 5254 5761
+ 1 5769
+ 5273 5765
+ 5 5771
= 5772 8
= 5771 1
+ 5254 5760
+ 5251 5775
+ 5273 5764
+ 5270 5777
= 5778 5291
+ 5273 5298
+ 5271 5307
= 5780 5781
* 112 519
+ 5783 8
+ 5783 1
+ 5 5785
= 5784 5786
all 5787
spec 34 5254 883
spec 5788 5252 5789
spec 5782 112 5790
refl 5776
law 5792
subst 5779 5775 5705 5791 5793
+ 5273 5291
+ 5270 5307
= 5795 5796
spec 5788 5251 5789
spec 5797 5760 5798
subst 5774 5776 5706 5794 5799
refl 5770
law 5801
subst 5773 5769 5706 5800 5802
+ 5273 8
+ 5 5307
= 5804 5805
spec 5788 1 5789
spec 5806 5761 5807
subst 5768 5770 5707 5803 5808
+ 112 5385
+ 5254 5810
+ 127 5388
+ 5273 5812
= 5813 5307
= 5812 1
+ 112 5384
+ 1 5816
+ 127 5387
+ 5 5818
= 5819 8
= 5818 1
+ 112 5252
+ 5251 5822
+ 127 5271
+ 5270 5824
= 5825 5291
= 128 4163
spec 15 112 883
spec 5827 5252 5828
refl 5823
law 5830
subst 5826 5822 5760 5829 5831
+ 127 5291
+ 5270 128
= 5833 5834
+ 364 8
+ 5 2715
= 5836 5837
all 5838
spec 34 112 883
spec 5839 5251 5840
spec 5835 5252 5841
subst 5821 5823 5761 5832 5842
refl 5817
law 5844
subst 5820 5816 5761 5843 5845
+ 127 8
+ 5 128
= 5847 5848
spec 5839 1 5840
spec 5849 5384 5850
subst 5815 5817 5762 5846 5851
refl 5811
law 5853
subst 5814 5810 5762 5852 5854
+ 5650 1
+ 5273 128
= 5856 5857
+ 5783 5
+ 5859 1
= 5860 5784
all 5861
spec 23 5254 883
spec 5862 112 5863
spec 5858 5385 5864
subst 5759 5811 5763 5855 5865
subst 5759 5763 5707 5809 5866
refl 5755
law 5868
subst 5758 5754 5707 5867 5869
+ 5651 1
+ 5272 5856
= 5871 5872
spec 5316 5255 5317
spec 5873 5385 5874
subst 5704 5755 5708 5870 5875
subst 5704 5708 5657 5753 5876
refl 5700
law 5878
subst 5703 5699 5657 5877 5879
+ 5652 1
+ 17 5871
= 5881 5882
spec 5328 5256 5329
spec 5883 5385 5884
subst 5654 5700 5658 5880 5885
subst 5654 5658 5260 5698 5886
+ 5257 4000
+ 5652 5240
= 5889 5881
= 5240 1
* 5378 1
* 5381 5
= 5893 1
* 5377 1
+ 55 5895
* 5380 5
+ 719 5897
= 5898 1
+ 1 5895
+ 5 5897
= 5901 8
= 5897 1
* 5250 1
+ 5904 5586
* 5269 5
* 512 5
+ 5906 5907
= 5908 1
+ 5251 5586
+ 5270 5907
= 5911 5291
* 512 1
= 5913 5599
spec 66 364 883
spec 5914 1 5915
refl 5910
law 5917
subst 5912 5586 5252 5916 5918
+ 1 5907
= 5908 5920
= 5906 1
* 127 5252
* 364 5271
= 5924 1
* 1 127
* 5926 364
* 5254 1
* 5 5586
= 5928 5929
spec 86 1 883
spec 85 127 5931
spec 5930 364 5932
* 127 1
* 5934 364
* 364 5
* 5936 512
= 5937 5599
= 5586 5252
spec 66 127 883
spec 5939 1 5940
refl 5935
law 5942
subst 5938 5934 5926 5941 5943
= 1 5937
* 5936 1
* 364 59
= 5946 5947
* 5907 1
* 512 59
= 5949 5950
all 5951
spec 86 127 883
spec 5952 1 5953
spec 5948 364 5954
subst 5945 5935 5923 5955 5943
subst 5925 5935 5927 5944 5956
subst 5925 5927 5251 5933 5957
* 127 5586
* 364 5907
= 5960 5586
refl 5959
law 5962
subst 5961 5586 5252 5916 5963
* 5269 1
* 364 5913
= 5965 5966
spec 5952 364 5953
spec 5967 1 5968
subst 5922 5959 5923 5964 5969
subst 5922 5923 5251 5958 5970
refl 5905
law 5972
subst 5921 5904 5251 5971 5973
subst 5909 5910 5384 5919 5974
* 5380 1
+ 5965 5913
= 5976 5977
* 5541 1
* 5310 1
+ 5980 59
= 5979 5981
all 5982
spec 80 5250 883
spec 5983 364 5984
spec 5978 1 5985
subst 5903 5905 5384 5975 5986
refl 5900
law 5988
subst 5902 5895 5384 5987 5989
+ 1 5897
= 5898 5991
spec 56 1 883
refl 5896
law 5994
subst 5992 55 1 5993 5995
subst 5899 5900 5385 5990 5996
* 5381 1
+ 55 5976
= 5998 5999
spec 5593 5377 5594
spec 6000 1 6001
subst 5894 5896 5385 5997 6002
= 5240 64
subst 6004 1645 5378 5633 5243
subst 5891 5892 5385 6003 6005
refl 5888
law 6007
subst 5890 4000 5385 6006 6008
+ 1 5240
= 5248 6010
= 5236 1
= 5236 4163
= 5235 1
= 5235 70
refl 5230
law 6016
subst 6015 1645 5378 5633 6017
subst 6014 5411 5264 5457 6018
refl 5231
law 6020
subst 6013 5230 5264 6019 6021
subst 6012 5294 5257 5332 6022
+ 5231 4000
refl 6024
law 6025
subst 6011 5231 5257 6023 6026
subst 5249 5888 5649 6009 6027
subst 5249 5649 5260 5887 6028
subst 5249 5260 5224 5648 6029
subst 5238 4000 17 5247 6030
subst 5229 5231 512 5234 6031
mp 5225 5226 6032
intro 6033
mp 5222 883 6034
intro 6035
gen 6036
mp 5216 883 6037
intro 6038
dne 6039
mp 5213 883 6040
intro 6041
gen 6042
mp 465 5208 6043
intro 6044
dne 6045
mp 479 5202 6046
intro 6047
intro 6048
intro 6049
gen 6050
gen 6051
gen 6052
gen 6053
gen 6054
mp 489 5195 6055
intro 6056
* 127 112
+ 6058 17
* 666 6059
+ 112 6060
= 6061 1
* 5 112
* 1 6063
* 17 112
* 1 6065
* 112 112
* 17 6067
* 1 6068
+ 17 6065
+ 5 6070
+ 6069 6071
+ 6066 6072
+ 6064 6073
+ 64 6074
* 5 6059
+ 6076 112
* 6077 561
+ 6078 17
= 1 6079
= 6079 1
+ 6069 6070
+ 6066 6082
+ 6064 6083
+ 64 6084
+ 6085 5
* 5 17
* 17 127
* 5 6088
* 112 127
* 5 6090
* 127 127
* 112 6092
* 5 6093
+ 112 6090
+ 6094 6095
+ 6091 6096
+ 6089 6097
+ 6087 6098
+ 6099 17
= 6100 1
+ 6084 5
+ 64 6102
+ 6098 17
+ 6087 6104
+ 6087 1
= 6105 6106
= 6104 1
+ 6083 5
+ 6064 6109
+ 6097 17
+ 6089 6111
+ 6089 1
= 6112 6113
= 6111 1
+ 6082 5
+ 6066 6116
+ 6096 17
+ 6091 6118
+ 6091 1
= 6119 6120
= 6118 1
+ 6070 5
+ 6069 6123
+ 6095 17
+ 6094 6125
+ 6094 1
= 6126 6127
= 6125 1
+ 5 6065
+ 17 6130
+ 112 25
+ 17 113
= 6132 6133
all 5849
spec 34 17 883
spec 6135 5 6136
spec 6134 6065 6137
+ 6065 5
+ 17 6139
+ 6090 17
+ 112 6141
= 6142 113
+ 6090 1
+ 1 6090
= 6144 6145
spec 15 6065 883
spec 6146 5 6147
refl 6140
law 6149
subst 6143 6139 6130 6148 6150
+ 6095 1
+ 112 6144
= 6152 6153
+ 2820 1
= 6155 5847
all 6156
spec 23 17 883
spec 6157 6065 6158
spec 6154 5 6159
subst 6129 6140 6131 6151 6160
subst 6129 6131 6071 6138 6161
refl 6124
law 6163
subst 6128 6123 6071 6162 6164
+ 6096 1
+ 6094 6152
= 6166 6167
* 364 364
* 127 6169
* 17 6170
+ 6171 5
+ 6172 1
+ 6171 8
= 6173 6174
all 6175
spec 23 6069 883
spec 6176 6070 6177
spec 6168 5 6178
subst 6122 6124 6072 6165 6179
refl 6117
law 6181
subst 6121 6116 6072 6180 6182
+ 6097 1
+ 6091 6166
= 6184 6185
* 17 5250
+ 6187 5
+ 6188 1
+ 6187 8
= 6189 6190
all 6191
spec 23 6066 883
spec 6192 6082 6193
spec 6186 5 6194
subst 6115 6117 6073 6183 6195
refl 6110
law 6197
subst 6114 6109 6073 6196 6198
+ 6098 1
+ 6089 6184
= 6200 6201
* 112 364
* 17 6203
+ 6204 5
+ 6205 1
+ 6204 8
= 6206 6207
all 6208
spec 23 6064 883
spec 6209 6083 6210
spec 6202 5 6211
subst 6108 6110 6074 6199 6212
refl 6103
law 6214
subst 6107 6102 6074 6213 6215
+ 6099 1
+ 6087 6200
= 6217 6218
+ 6139 1
+ 6065 8
= 6220 6221
all 6222
spec 23 64 883
spec 6223 6084 6224
spec 6219 5 6225
subst 6101 6103 6075 6216 6226
= 6079 42
= 6078 1
+ 6066 17
+ 64 6230
+ 51 112
* 6231 6232
+ 6091 112
+ 6087 6234
* 6235 5570
= 6236 1
+ 64 6064
+ 6238 6083
+ 6087 6089
+ 6240 1
+ 6087 6113
= 6241 6242
spec 6223 6064 6224
spec 6243 6083 6244
* 64 6232
* 6230 6232
+ 6246 6247
* 6087 5570
* 6234 5570
+ 6249 6250
= 6251 1
+ 6238 6247
+ 6240 6250
= 6254 6241
= 6250 1
+ 6066 6069
+ 6257 6070
+ 6091 6094
+ 6259 1
+ 6091 6127
= 6260 6261
spec 6192 6069 6193
spec 6262 6070 6263
* 6066 6232
* 17 6232
+ 6265 6266
* 6091 5570
* 112 5570
+ 6268 6269
= 6270 1
+ 6257 6266
+ 6259 6269
= 6273 6260
= 6269 1
+ 5424 6065
* 112 51
+ 6277 6090
= 6278 6145
spec 53 17 883
refl 6276
law 6281
subst 6279 5424 17 6280 6282
* 112 216
+ 6277 238
= 6284 6285
* 127 8
* 127 5
+ 6288 5934
= 6287 6289
all 6290
spec 74 17 883
spec 6291 51 6292
spec 6286 112 6293
subst 6275 6276 6070 6283 6294
refl 6272
law 6296
subst 6274 6266 6070 6295 6297
+ 1 6269
= 6270 6299
= 6268 1
* 6066 51
* 6066 112
+ 6302 6303
* 6091 51
* 6091 127
+ 6305 6306
= 6307 1
+ 6066 6303
+ 6091 6306
= 6310 6120
= 6306 1
* 6065 112
* 1 6313
* 6090 127
* 5 6315
= 6316 59
* 6090 1
* 112 5934
= 6318 6319
* 6288 1
* 127 59
= 6321 6322
all 6323
spec 86 17 883
spec 6324 112 6325
spec 6320 112 6326
refl 6314
law 6328
subst 6317 6313 6068 6327 6329
* 6091 1
* 5 6318
= 6331 6332
spec 85 6065 5931
spec 6333 112 6334
subst 6312 6314 6069 6330 6335
refl 6309
law 6337
subst 6311 6303 6069 6336 6338
+ 1 6306
= 6307 6340
spec 53 6066 883
refl 6304
law 6343
subst 6341 6302 6066 6342 6344
subst 6308 6309 6257 6339 6345
* 6091 216
+ 6305 6331
= 6347 6348
* 6187 8
* 6187 5
* 6187 1
+ 6351 6352
= 6350 6353
all 6354
spec 74 6066 883
spec 6355 51 6356
spec 6349 112 6357
subst 6301 6304 6257 6346 6358
refl 6267
law 6360
subst 6300 6265 6257 6359 6361
subst 6271 6272 6258 6298 6362
* 6234 1
+ 6331 238
= 6364 6365
* 6188 1
+ 6352 59
= 6367 6368
all 6369
spec 80 6066 883
spec 6370 17 6371
spec 6366 6232 6372
subst 6256 6267 6258 6363 6373
subst 6256 6258 6083 6264 6374
refl 6253
law 6376
subst 6255 6247 6083 6375 6377
+ 1 6250
= 6251 6379
= 6249 1
* 64 51
* 64 112
+ 6382 6383
* 6087 51
* 6087 127
+ 6385 6386
= 6387 1
+ 64 6383
+ 6087 6386
= 6390 6106
* 6087 1
* 5 70
= 6392 6393
spec 85 5 5931
spec 6394 112 6395
refl 6389
law 6397
subst 6391 6383 6064 6396 6398
+ 1 6386
= 6387 6400
spec 53 64 883
refl 6384
law 6403
subst 6401 6382 64 6402 6404
subst 6388 6389 6238 6399 6405
* 6087 216
+ 6385 6392
= 6407 6408
* 6065 8
* 6065 5
* 6065 1
+ 6411 6412
= 6410 6413
all 6414
spec 74 64 883
spec 6415 51 6416
spec 6409 112 6417
subst 6381 6384 6238 6406 6418
refl 6248
law 6420
subst 6380 6246 6238 6419 6421
subst 6252 6253 6239 6378 6422
* 6235 1
+ 6392 6364
= 6424 6425
* 6139 1
+ 6412 59
= 6427 6428
all 6429
spec 80 64 883
spec 6430 6230 6431
spec 6426 6232 6432
subst 6237 6248 6239 6423 6433
subst 6237 6239 6085 6245 6434
* 6231 283
* 6235 561
= 6437 6424
= 561 1
+ 112 51
spec 5827 51 5828
= 1 5602
= 5602 1
+ 112 0
s 6444
= 5609 193
add0 112
law 6447
refl 6445
law 6449
subst 6446 6444 112 6448 6450
addS 112 0
law 6452
subst 6443 6445 283 6451 6453
refl 6440
law 6455
subst 6442 6440 283 6454 6456
subst 6439 6440 6232 6441 6457
refl 6436
law 6459
subst 6438 283 6232 6458 6460
* 1 561
= 6078 6462
= 6077 1
+ 64 6066
+ 6465 17
+ 6087 6091
+ 6467 1
+ 6087 6120
= 6468 6469
spec 6223 6066 6224
spec 6470 17 6471
= 6077 3023
= 6076 1
* 1 6130
* 5 25
+ 6087 59
= 6476 6477
spec 73 5 5475
spec 6478 6065 6479
= 6076 59
= 6059 1
= 6059 42
= 5934 5926
spec 66 112 883
spec 6484 17 6485
refl 445
law 6487
subst 6483 348 6065 6486 6488
subst 6482 6139 6130 6148 6489
refl 448
law 6491
subst 6481 445 6130 6490 6492
subst 6474 6475 6465 6480 6493
refl 449
law 6495
subst 6473 448 6465 6494 6496
subst 6464 6466 6231 6472 6497
refl 450
law 6499
subst 6463 449 6231 6498 6500
subst 6229 6436 6233 6461 6501
subst 6229 6233 6085 6435 6502
refl 451
law 6504
subst 6228 450 6085 6503 6505
subst 6081 6086 6075 6227 6506
subst 6080 451 6075 6507 6505
+ 6069 6130
+ 6066 6509
+ 6064 6510
+ 64 6511
+ 17 6512
+ 17 6090
+ 6094 6514
+ 6091 6515
+ 6089 6516
+ 6087 6517
+ 112 6518
= 6519 1
+ 17 6511
+ 64 6521
+ 112 6517
+ 6087 6523
= 6524 6106
= 6523 1
+ 17 6510
+ 6064 6527
+ 112 6516
+ 6089 6529
= 6530 6113
= 6529 1
+ 17 6509
+ 6066 6533
+ 112 6515
+ 6091 6535
= 6536 6120
= 6535 1
+ 6069 6131
+ 112 6514
+ 6094 6540
= 6541 6127
refl 6539
law 6543
subst 6542 6131 6071 6138 6544
+ 112 6127
+ 6094 113
= 6546 6547
spec 6135 6069 6136
spec 6548 6130 6549
subst 6538 6539 6072 6545 6550
refl 6534
law 6552
subst 6537 6533 6072 6551 6553
+ 112 6120
+ 6091 113
= 6555 6556
spec 6135 6066 6136
spec 6557 6509 6558
subst 6532 6534 6073 6554 6559
refl 6528
law 6561
subst 6531 6527 6073 6560 6562
+ 112 6113
+ 6089 113
= 6564 6565
spec 6135 6064 6136
spec 6566 6510 6567
subst 6526 6528 6074 6563 6568
refl 6522
law 6570
subst 6525 6521 6074 6569 6571
+ 112 6106
+ 6087 113
= 6573 6574
spec 6135 64 6136
spec 6575 6511 6576
subst 6520 6522 6075 6572 6577
= 6061 113
= 6060 1
* 1 112
+ 1 6581
+ 51 6582
* 6583 6130
* 5 127
+ 5 6585
+ 51 6586
* 6587 6514
= 6588 1
+ 6064 6257
+ 64 6590
+ 6130 6591
+ 6089 6259
+ 6087 6593
+ 6514 6594
= 6595 1
+ 6069 6065
+ 6066 6597
+ 6064 6598
+ 64 6599
+ 5 6600
+ 6094 6090
+ 6091 6602
+ 6089 6603
+ 6087 6604
+ 17 6605
= 6606 1
+ 5 6599
+ 64 6608
+ 17 6604
+ 6087 6610
= 6611 6106
= 6610 1
+ 5 6598
+ 6064 6614
+ 17 6603
+ 6089 6616
= 6617 6113
= 6616 1
+ 5 6597
+ 6066 6620
+ 17 6602
+ 6091 6622
= 6623 6120
+ 17 6127
+ 6094 25
= 6625 6626
spec 5680 6069 5681
spec 6627 6065 6628
refl 6621
law 6630
subst 6624 6620 6509 6629 6631
+ 17 6120
+ 6091 25
= 6633 6634
spec 5680 6066 5681
spec 6635 6597 6636
subst 6619 6621 6510 6632 6637
refl 6615
law 6639
subst 6618 6614 6510 6638 6640
+ 17 6113
+ 6089 25
= 6642 6643
spec 5680 6064 5681
spec 6644 6598 6645
subst 6613 6615 6511 6641 6646
refl 6609
law 6648
subst 6612 6608 6511 6647 6649
+ 17 6106
+ 6087 25
= 6651 6652
spec 5680 64 5681
spec 6653 6599 6654
subst 6607 6609 6512 6650 6655
+ 6065 6591
+ 5 6657
+ 6090 6594
+ 17 6659
= 6660 25
= 6659 1
+ 6065 6590
+ 64 6663
+ 6090 6593
+ 6087 6665
= 6666 6106
= 6665 1
+ 6065 6257
+ 6064 6669
+ 6090 6259
+ 6089 6671
= 6672 6113
= 6671 1
+ 6065 6069
+ 6066 6675
+ 6090 6094
+ 6091 6677
= 6678 6120
spec 6146 6069 6147
refl 6676
law 6681
subst 6679 6675 6597 6680 6682
+ 6090 6120
+ 6091 6144
= 6684 6685
+ 5250 8
+ 5250 1
+ 5 6688
= 6687 6689
all 6690
spec 34 6065 883
spec 6691 6066 6692
spec 6686 6069 6693
subst 6674 6676 6598 6683 6694
refl 6670
law 6696
subst 6673 6669 6598 6695 6697
+ 6090 6113
+ 6089 6144
= 6699 6700
spec 6691 6064 6692
spec 6701 6257 6702
subst 6668 6670 6599 6698 6703
refl 6664
law 6705
subst 6667 6663 6599 6704 6706
+ 6090 6106
+ 6087 6144
= 6708 6709
spec 6691 64 6692
spec 6710 6590 6711
subst 6662 6664 6600 6707 6712
refl 6658
law 6714
subst 6661 6657 6600 6713 6715
+ 6514 1
+ 17 6144
= 6717 6718
spec 5328 6065 5329
spec 6719 6591 6720
subst 6596 6658 6601 6716 6721
subst 6596 6601 6512 6656 6722
* 51 6130
* 6582 6130
+ 6724 6725
* 51 6514
* 6586 6514
+ 6727 6728
= 6729 1
+ 6130 6725
+ 6514 6728
= 6732 6717
= 6728 1
+ 6064 6069
+ 6465 6735
+ 6089 6094
+ 6467 6737
= 6738 1
+ 6066 6735
+ 64 6740
+ 6091 6737
+ 6087 6742
= 6743 6106
+ 6091 6113
+ 6089 6120
= 6745 6746
+ 6187 1
+ 5 6748
= 6190 6749
all 6750
spec 34 6066 883
spec 6751 6064 6752
spec 6747 6069 6753
refl 6741
law 6755
subst 6744 6740 6590 6754 6756
spec 6470 6735 6471
subst 6739 6741 6591 6757 6758
* 6581 6130
+ 6475 6760
* 5 6514
* 6585 6514
+ 6762 6763
= 6764 1
+ 6465 6760
+ 6467 6763
= 6767 6468
= 6763 1
* 6581 5
* 6581 6065
+ 6770 6771
* 6585 17
* 6585 6090
+ 6773 6774
= 6775 1
+ 6064 6771
+ 6089 6774
= 6778 6113
= 6774 1
* 112 6065
* 1 6781
* 127 6090
* 5 6783
= 6784 59
= 6783 1
* 348 112
* 6058 127
= 6788 5926
refl 6787
law 6790
subst 6789 348 6065 6486 6791
= 1 6788
* 6058 1
* 127 238
= 6794 6795
all 5948
spec 86 112 883
spec 6797 17 6798
spec 6796 112 6799
subst 6793 6787 6781 6800 6791
subst 6786 6787 6313 6792 6801
subst 6786 6313 6068 6327 6802
refl 6782
law 6804
subst 6785 6781 6068 6803 6805
* 6585 1
* 5 5934
= 6807 6808
spec 85 112 5931
spec 6809 6065 6810
subst 6780 6782 6069 6806 6811
refl 6777
law 6813
subst 6779 6771 6069 6812 6814
+ 1 6774
= 6775 6816
= 6773 1
* 1 148
* 5 146
= 6820 59
spec 6484 5 6485
refl 6819
law 6823
subst 6821 148 6063 6822 6824
spec 6809 5 6810
subst 6818 6819 6064 6825 6826
refl 6772
law 6828
subst 6817 6770 6064 6827 6829
subst 6776 6777 6735 6815 6830
* 6585 25
+ 6773 6807
= 6832 6833
* 17 364
* 6835 8
* 6835 5
* 6835 1
+ 6837 6838
= 6836 6839
all 6840
spec 74 6581 883
spec 6841 5 6842
spec 6834 6065 6843
subst 6769 6772 6735 6831 6844
refl 6766
law 6846
subst 6768 6760 6735 6845 6847
+ 1 6763
= 6764 6849
refl 6761
law 6851
subst 6850 6475 6465 6480 6852
subst 6765 6766 6736 6848 6853
* 6586 1
+ 59 6807
= 6855 6856
spec 79 6581 5501
spec 6857 6130 6858
subst 6734 6761 6736 6854 6859
subst 6734 6736 6591 6759 6860
refl 6731
law 6862
subst 6733 6725 6591 6861 6863
+ 1 6728
= 6729 6865
= 6727 1
* 51 6065
+ 719 6868
* 51 6090
+ 1524 6870
= 6871 1
+ 5 6868
+ 17 6870
= 6874 25
spec 56 6065 883
refl 6873
law 6877
subst 6875 6868 6065 6876 6878
+ 1 6870
= 6871 6880
spec 56 5 883
refl 6869
law 6883
subst 6881 719 5 6882 6884
subst 6872 6873 6130 6879 6885
* 51 25
+ 1524 55
= 6887 6888
* 51 8
+ 719 55
= 6890 6891
all 6892
spec 74 51 883
spec 6893 5 6894
spec 6889 6065 6895
subst 6867 6869 6130 6886 6896
refl 6726
law 6898
subst 6866 6724 6130 6897 6899
subst 6730 6731 6592 6864 6900
* 6587 1
+ 55 6855
= 6902 6903
spec 5593 6582 5594
spec 6904 6130 6905
subst 6589 6726 6592 6901 6906
subst 6589 6592 6512 6723 6907
* 6583 445
* 6587 6059
= 6910 6902
refl 6909
law 6912
subst 6911 445 6130 6490 6913
* 1 6059
= 6060 6915
= 666 1
+ 6582 51
+ 6586 51
= 6919 1
+ 51 6581
+ 1 6921
+ 5 216
+ 51 8
= 6923 6924
spec 34 1 883
spec 33 51 6926
spec 6925 6581 6927
+ 6581 51
+ 1 6929
+ 6585 51
+ 5 6931
= 6932 8
+ 6585 1
+ 1 6585
= 6934 6935
spec 15 6581 883
spec 6936 51 6937
refl 6930
law 6939
subst 6933 6929 6921 6938 6940
+ 6586 1
+ 5 6934
= 6942 6943
spec 22 6581 5371
spec 6944 51 6945
subst 6920 6930 6922 6941 6946
subst 6920 6922 6583 6928 6947
s 6582
= 1 6919
+ 6582 0
s 6951
+ 6586 0
s 6953
= 6954 193
add0 6582
law 6956
refl 6952
law 6958
subst 6955 6951 6582 6957 6959
addS 6582 0
law 6961
subst 6920 6952 6949 6960 6962
refl 6918
law 6964
subst 6950 6918 6949 6963 6965
= 666 193
= 568 1
* 6232 1
* 5570 5
= 6970 1
+ 55 238
+ 719 6288
= 6973 1
+ 1 238
+ 5 6288
= 6976 8
spec 6484 1 6485
refl 6975
law 6979
subst 6977 238 6581 6978 6980
+ 1 6288
= 6973 6982
refl 6972
law 6984
subst 6983 55 1 5993 6985
subst 6974 6975 6582 6981 6986
* 5570 1
+ 55 5934
= 6988 6989
spec 5593 112 5594
spec 6990 1 6991
subst 6971 6972 6582 6987 6992
= 568 64
refl 288
law 6995
subst 6994 283 6232 6458 6996
subst 6968 6969 6582 6993 6997
refl 444
law 6999
subst 6967 288 6582 6998 7000
subst 6917 6949 6918 6966 7001
subst 6917 6918 6583 6948 7002
refl 446
law 7004
subst 6916 444 6583 7003 7005
subst 6580 6909 6584 6914 7006
subst 6580 6584 6512 6908 7007
refl 447
law 7009
subst 6579 446 6512 7008 7010
subst 6062 6513 6075 6578 7011
subst 6062 6075 451 6508 7012
gen 7013
gen 7014
gen 7015
gen 7016
mp 456 6057 7017
intro 7018
imp 423 4770
all 7020
imp 7021 89
all 7022
imp 7023 89
imp 204 7024
all 7025
spec 7025 1 883
spec 92 1 883
mp 92 7027 7028
intro 7029
imp 287 4770
all 7031
imp 7032 89
all 7033
imp 7034 89
imp 379 7035
imp 7025 7036
all 7037
= 7 0
imp 7039 89
all 7040
imp 7041 89
imp 7042 434
all 7043
imp 7044 89
all 7045
imp 7046 89
imp 97 7047
ind 7025
* 6 112
s 7050
* 7051 1
* 303 0
s 7053
= 7052 7054
imp 7055 89
all 7056
imp 7057 89
imp 7042 7058
all 7059
spec 7045 0 883
spec 181 1 883
imp 97 186
imp 3276 7063
= 665 17
imp 7065 89
all 7066
imp 7067 89
imp 108 3309
imp 7068 7069
all 7070
spec 125 193 883
spec 7071 0 7072
spec 7064 1 7073
mp 7042 7074 883
spec 97 1 883
mp 97 7075 7076
mp 180 7062 7077
intro 7078
dne 7079
intro 7080
gen 7081
mp 7060 7061 7082
intro 7083
intro 7084
mp 7048 7049 7085
spec 3963 5 3964
mp 102 7087 3966
mp 379 7088 883
mp 204 883 7089
= 7 561
imp 7091 89
all 7092
imp 7093 89
* 1760 17
s 7095
= 4780 7096
imp 7097 89
all 7098
imp 7099 89
imp 7094 7100
all 7101
imp 7102 89
all 7103
imp 7104 89
* 384 5
= 7106 4991
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
= 169 112
imp 7113 89
all 7114
imp 7115 89
= 113 112
imp 7117 89
all 7118
imp 7119 89
* 514 5
= 7121 5002
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 4761 7128
imp 4930 7129
imp 3411 7130
imp 3404 7131
imp 2907 3453
imp 229 7133
all 7134
* 685 5
s 5027
= 7136 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 379 7144
imp 3534 7145
imp 7135 7146
imp 3449 7147
all 7148
= 216 519
imp 7150 89
all 7151
imp 7152 89
= 59 690
imp 7154 89
all 7155
imp 7156 89
imp 363 7157
imp 229 7158
all 7159
* 1949 5
* 3607 1
s 7162
= 7161 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 379 7170
imp 375 7171
imp 7160 7172
imp 7153 7173
all 7174
all 7175
spec 400 112 883
spec 7176 17 7177
spec 7149 17 7178
spec 7132 5 7179
mp 359 7180 883
mp 371 7181 883
spec 92 17 883
mp 7120 7182 7183
mp 7116 7184 883
= 7 563
imp 7186 89
all 7187
imp 7188 89
* 5135 17
s 7190
= 5163 7191
imp 7192 89
all 7193
imp 7194 89
imp 7189 7195
all 7196
imp 7197 89
all 7198
imp 7199 89
= 7 887
imp 7201 89
all 7202
imp 7203 89
* 3708 1
* 3742 17
s 7206
= 7205 7207
imp 7208 89
all 7209
imp 7210 89
imp 7204 7211
all 7212
imp 7213 89
all 7214
imp 7215 89
* 127 7191
+ 7217 17
* 5135 7218
s 7219
= 5163 7220
imp 7221 89
all 7222
imp 7223 89
imp 7189 7224
all 7225
* 17 4991
+ 7227 1
spec 7214 7228 883
* 1949 1
= 7230 5
imp 7231 89
all 7232
imp 7233 89
s 5240
* 4828 7235
* 112 7235
+ 7237 5
* 1760 7238
s 7239
= 1 7220
* 5135 1
s 7242
* 127 7243
+ 7244 1
* 5135 7245
s 7246
* 5137 7243
= 7247 7248
* 3742 1
s 7250
* 5 7251
+ 7252 1
* 3742 7253
s 7254
* 3742 5
s 7256
* 7257 7251
= 7255 7258
all 7259
spec 411 1760 883
spec 7260 112 7261
spec 7249 5 7262
refl 7240
law 7264
subst 7241 7240 7236 7263 7265
= 1 127
imp 7267 89
* 5137 7191
= 5163 7269
imp 7270 89
all 7271
imp 7272 89
* 3742 364
s 7274
= 7230 7275
imp 7276 89
all 7277
imp 7278 89
* 7275 5
= 7230 7280
imp 7281 89
all 7282
imp 7283 89
imp 7279 7284
= 5087 17
imp 7286 89
all 7287
imp 7288 89
= 5087 69
imp 7290 89
all 7291
imp 7292 89
imp 7289 7293
all 7294
* 193 512
s 7296
spec 249 7297 883
spec 7295 4828 7298
spec 7285 7235 7299
= 7 364
imp 7301 89
all 7302
imp 7303 89
= 7205 7275
imp 7305 89
all 7306
imp 7307 89
imp 752 7308
spec 7309 1 883
spec 209 127 2089
spec 251 127 2091
mp 7189 7312 883
mp 2723 7311 7313
mp 7268 7314 883
mp 7304 7310 7315
mp 5167 7300 7316
mp 7273 883 7317
intro 7318
* 3742 112
s 7320
* 7275 7321
= 7205 7322
imp 7323 89
all 7324
imp 7325 89
subst 2139 1 127 883 2141
* 887 690
s 7328
* 7329 1
= 7330 5
imp 7331 89
all 7332
imp 7333 89
* 7235 4828
= 1 7269
* 5137 1
* 1 5137
= 7337 7338
spec 66 4828 883
spec 7339 7235 7340
refl 7236
law 7342
subst 7336 7236 7335 7341 7343
* 563 519
s 7345
* 7346 1
= 7347 7191
imp 7348 89
all 7349
imp 7350 89
= 7330 7321
imp 7352 89
all 7353
imp 7354 89
* 7321 5
= 7330 7356
imp 7357 89
all 7358
imp 7359 89
imp 7355 7360
* 904 1117
s 7362
* 7363 1
= 7364 17
imp 7365 89
all 7366
imp 7367 89
= 7364 69
imp 7369 89
all 7370
imp 7371 89
imp 7368 7372
all 7373
* 561 512
s 7375
spec 249 7376 883
spec 7374 7235 7377
spec 7361 4828 7378
* 7376 17
= 7380 7235
spec 7349 17 883
mp 7381 7382 883
intro 7383
mp 7351 7379 7384
subst 7334 7335 7236 7344 7385
subst 7326 127 1 7327 7386
mp 7273 883 7387
intro 7388
mp 7268 7319 7389
intro 7390
dne 7391
subst 7234 7236 7240 7266 7392
intro 7393
gen 7394
mp 7226 7229 7395
intro 7396
mp 7216 883 7397
intro 7398
gen 7399
mp 7109 883 7400
intro 7401
dne 7402
mp 7200 883 7403
intro 7404
gen 7405
mp 7112 7185 7406
intro 7407
dne 7408
mp 7105 883 7409
intro 7410
gen 7411
mp 7023 7090 7412
intro 7413
dne 7414
intro 7415
intro 7416
gen 7417
mp 7038 7086 7418
mp 7026 7030 7419
intro 7420
intro 7421
gen 7422
gen 7423
mp 443 7019 7424
intro 7425
* 17 1882
+ 7427 5
* 112 7428
s 7429
= 7430 1
* 17 17
* 5 7432
* 1 7433
* 1 17
+ 7435 6087
+ 7434 7436
+ 51 7437
s 348
* 7439 1882
= 1 7440
= 7440 1
+ 51 6087
+ 51 7435
* 7443 7444
+ 51 6065
+ 51 6063
* 7446 7447
= 7448 1
+ 7434 6087
+ 7444 7450
* 5 6068
+ 7452 6065
+ 7447 7453
= 7454 1
+ 7435 7450
+ 51 7456
+ 6063 7453
+ 51 7458
= 7459 216
+ 7452 1
+ 6063 7461
+ 6063 1
+ 7452 7463
= 7462 7464
+ 6088 8
+ 6088 1
+ 5 7467
= 7466 7468
all 7469
spec 34 7435 883
spec 7470 7434 7471
spec 7465 6087 7472
refl 7457
law 7474
subst 7460 7456 7437 7473 7475
+ 7447 1
+ 51 7463
= 7477 7478
+ 5589 1
= 7480 6924
all 7481
spec 23 51 883
spec 7482 7435 7483
spec 7479 7450 7484
subst 7455 7457 7438 7476 7485
* 51 7444
* 6087 7444
+ 7487 7488
* 51 7447
* 6065 7447
+ 7490 7491
= 7492 1
+ 7444 7488
+ 7447 7491
= 7495 7477
= 7491 1
+ 6087 7434
+ 6065 1
+ 1 6065
= 7499 7500
spec 15 6087 883
spec 7501 7434 7502
* 6087 7435
+ 6385 7504
* 6065 51
* 6065 6063
+ 7506 7507
= 7508 1
+ 6087 7504
+ 6065 7507
= 7511 7499
= 7507 1
* 1 7432
* 5 7514
* 5 6067
* 17 7516
= 7517 1
* 64 7432
spec 6394 7432 6395
* 59 7432
* 69 6067
* 1 6067
= 7522 7523
= 70 7435
spec 66 5 883
spec 7525 1 7526
refl 7521
law 7528
subst 7524 59 64 7527 7529
= 1 7522
* 148 1
* 112 59
= 7532 7533
all 7534
spec 86 5 883
spec 7535 1 7536
spec 84 7432 7537
subst 7531 7521 7515 7538 7529
subst 7518 7521 7519 7530 7539
subst 7518 7519 7434 7520 7540
* 17 7435
* 5 7542
* 112 6063
* 17 7544
= 7545 70
= 7544 1
* 7435 17
* 6063 1
* 5 238
= 7549 7550
spec 85 17 5931
spec 7551 17 7552
* 70 17
* 148 112
= 7555 6581
= 238 6581
spec 66 17 883
spec 7557 1 7558
refl 7554
law 7560
subst 7556 70 7435 7559 7561
= 1 7555
spec 6324 1 6325
spec 7534 17 7564
subst 7563 7554 7542 7565 7561
subst 7547 7554 7548 7562 7566
subst 7547 7548 7514 7553 7567
refl 7543
law 7569
subst 7546 7542 7514 7568 7570
* 17 238
= 6412 7572
spec 7535 17 7536
spec 7573 7435 7574
subst 7513 7543 7515 7571 7575
subst 7513 7515 7434 7541 7576
refl 7510
law 7578
subst 7512 7504 7434 7577 7579
+ 1 7507
= 7508 7581
spec 53 6087 883
refl 7505
law 7584
subst 7582 6385 6087 7583 7585
subst 7509 7510 7498 7580 7586
* 6065 216
+ 7506 6412
= 7588 7589
* 6090 8
* 6090 5
+ 7592 6318
= 7591 7593
all 7594
spec 74 6087 883
spec 7595 51 7596
spec 7590 7435 7597
subst 7497 7505 7498 7587 7598
subst 7497 7498 7450 7503 7599
refl 7494
law 7601
subst 7496 7488 7450 7600 7602
+ 1 7491
= 7492 7604
= 7490 1
* 51 51
* 51 7435
+ 7607 7608
* 51 6063
+ 7607 7610
= 7611 1
+ 51 7608
+ 51 7610
= 7614 216
spec 56 7435 883
refl 7613
law 7617
subst 7615 7608 7435 7616 7618
+ 1 7610
= 7611 7620
spec 56 51 883
refl 7609
law 7623
subst 7621 7607 51 7622 7624
subst 7612 7613 7444 7619 7625
* 51 216
+ 7607 55
= 7627 7628
spec 6893 51 6894
spec 7629 7435 7630
subst 7606 7609 7444 7626 7631
refl 7489
law 7633
subst 7605 7487 7444 7632 7634
subst 7493 7494 7451 7603 7635
* 7446 1
+ 55 6412
= 7637 7638
spec 5593 6087 5594
spec 7639 7444 7640
subst 7449 7489 7451 7636 7641
subst 7449 7451 7438 7486 7642
* 7443 402
* 7446 1882
= 7645 7637
= 1882 1
+ 7435 51
+ 1 6063
= 7463 7649
spec 15 7435 883
spec 7650 51 7651
s 7435
+ 6063 51
= 1 7654
= 7654 1
+ 7435 0
s 7657
+ 6063 0
s 7659
= 7660 193
add0 7435
law 7662
refl 7658
law 7664
subst 7661 7657 7435 7663 7665
addS 7435 0
law 7667
subst 7656 7658 7653 7666 7668
refl 7648
law 7670
subst 7655 7648 7653 7669 7671
= 1882 193
refl 402
law 7674
subst 7673 70 7435 7559 7675
subst 7647 7653 7648 7672 7676
subst 7647 7648 7444 7652 7677
refl 7644
law 7679
subst 7646 402 7444 7678 7680
* 1 1882
= 7440 7682
= 7439 1
+ 6087 51
spec 7501 51 7502
s 6087
+ 6065 51
= 1 7688
= 7688 1
+ 6087 0
s 7691
+ 6065 0
s 7693
= 7694 193
add0 6087
law 7696
refl 7692
law 7698
subst 7695 7691 6087 7697 7699
addS 6087 0
law 7701
subst 7690 7692 7687 7700 7702
refl 7685
law 7704
subst 7689 7685 7687 7703 7705
= 7439 193
spec 7557 5 7558
refl 407
law 7709
subst 7707 69 6087 7708 7710
subst 7684 7687 7685 7706 7711
subst 7684 7685 7443 7686 7712
refl 408
law 7714
subst 7683 407 7443 7713 7715
subst 7442 7644 7445 7681 7716
subst 7442 7445 7438 7643 7717
subst 7441 408 7438 7718 7715
+ 7437 51
+ 6063 6065
+ 7452 7721
+ 7722 51
= 7723 1
+ 51 7436
+ 7434 7725
+ 7452 216
+ 51 7461
= 7727 7728
* 17 6093
+ 7730 8
+ 7730 1
+ 5 7732
= 7731 7733
all 7734
spec 34 7434 883
spec 7735 51 7736
spec 7729 7436 7737
+ 7436 51
+ 7434 7739
+ 7721 51
+ 7452 7741
= 7742 7461
= 7741 1
+ 7435 7443
+ 6063 216
= 7746 7478
spec 7470 51 7471
spec 7747 6087 7748
+ 7435 7685
+ 6063 7688
= 7751 7463
refl 7750
law 7753
subst 7752 7685 7443 7686 7754
+ 7721 1
+ 6063 7499
= 7756 7757
+ 6088 5
+ 7759 1
= 7760 7466
all 7761
spec 23 7435 883
spec 7762 6087 7763
spec 7758 51 7764
subst 7744 7750 7745 7755 7765
subst 7744 7745 7725 7749 7766
refl 7740
law 7768
subst 7743 7739 7725 7767 7769
+ 7722 1
+ 7452 7756
= 7771 7772
+ 7730 5
+ 7774 1
= 7775 7731
all 7776
spec 23 7434 883
spec 7777 7436 7778
spec 7773 51 7779
subst 7724 7740 7726 7770 7780
subst 7724 7726 7438 7738 7781
s 7437
= 1 7723
+ 7437 0
s 7785
+ 7722 0
s 7787
= 7788 193
add0 7437
law 7790
refl 7786
law 7792
subst 7789 7785 7437 7791 7793
addS 7437 0
law 7795
subst 7724 7786 7783 7794 7796
refl 7720
law 7798
subst 7784 7720 7783 7797 7799
= 7430 193
= 7429 1
* 1 6087
+ 7803 5
+ 1 7804
* 17 7805
* 5 6065
+ 7807 17
+ 5 7808
* 112 7809
= 7810 1
* 17 7804
+ 70 7812
* 112 7808
+ 148 7814
= 7815 1
+ 7435 7812
+ 6063 7814
= 7818 7463
= 7814 1
* 17 7803
+ 7821 69
* 112 7807
+ 7823 348
= 7824 1
+ 7434 69
+ 7452 348
= 7827 7461
refl 7826
law 7829
subst 7828 69 6087 7708 7830
+ 1 348
= 7824 7832
= 7823 1
* 17 6087
* 1 7835
* 5 6781
= 7837 59
= 6781 1
* 6087 17
spec 7573 17 7574
* 69 17
= 6787 6581
refl 7842
law 7844
subst 7843 69 6087 7708 7845
= 1 6787
* 348 1
* 112 70
= 7848 7849
spec 6324 5 6325
spec 7850 17 7851
subst 7847 7842 7835 7852 7845
subst 7839 7842 7840 7846 7853
subst 7839 7840 7433 7841 7854
refl 7836
law 7856
subst 7838 7835 7433 7855 7857
* 7435 6087
spec 7551 6087 7552
* 70 6087
* 148 6065
= 7862 6066
refl 7861
law 7864
subst 7863 70 7435 7559 7865
= 1 7862
spec 7534 6087 7564
subst 7867 7861 7821 7868 7865
subst 7834 7861 7859 7866 7869
subst 7834 7859 7836 7860 7870
subst 7834 7836 7434 7858 7871
refl 7822
law 7873
subst 7833 7821 7434 7872 7874
subst 7825 7826 7450 7831 7875
+ 7807 1
* 112 7877
+ 7823 238
= 7878 7879
spec 6291 7803 6292
spec 7880 5 7881
subst 7820 7822 7450 7876 7882
refl 7817
law 7884
subst 7819 7812 7450 7883 7885
+ 1 7814
= 7815 7887
refl 7813
law 7889
subst 7888 70 7435 7559 7890
subst 7816 7817 7456 7886 7891
spec 6291 1 6292
spec 5437 7804 7893
subst 7811 7813 7456 7892 7894
subst 7811 7456 7437 7473 7895
= 7429 238
= 7428 1
+ 7804 1
+ 7808 5
= 7900 1
+ 7803 13
+ 7807 8
+ 5 7877
= 7903 7904
* 17 6090
+ 7906 8
+ 7906 1
+ 5 7908
= 7907 7909
all 7910
spec 34 7803 883
spec 7911 1 7912
spec 7905 5 7913
+ 7803 8
+ 7807 18
= 7916 7877
refl 7915
law 7918
subst 7917 8 13 5638 7919
+ 7808 1
+ 7807 25
= 7921 7922
+ 7906 5
+ 7924 1
= 7925 7907
all 7926
spec 23 7803 883
spec 7927 5 7928
spec 7923 1 7929
subst 7901 7915 7902 7920 7930
subst 7901 7902 7805 7914 7931
= 7428 13
= 7427 1
* 5 7444
* 17 7447
= 7936 1
+ 5 7803
spec 4739 7803 4740
* 5 7435
+ 5421 7940
* 17 6063
+ 5424 7942
= 7943 1
+ 5 7940
+ 17 7942
= 7946 25
= 7942 1
* 64 17
spec 6394 17 6395
* 59 17
* 69 112
= 7952 6581
refl 7951
law 7954
subst 7953 59 64 7527 7955
= 1 7952
spec 84 17 7537
subst 7957 7951 7940 7958 7955
subst 7948 7951 7949 7956 7959
subst 7948 7949 7803 7950 7960
refl 7945
law 7962
subst 7947 7940 7803 7961 7963
+ 1 7942
= 7943 7965
refl 7941
law 7967
subst 7966 5421 5 5447 7968
subst 7944 7945 7938 7964 7969
spec 5454 7435 5455
subst 7937 7941 7938 7970 7971
subst 7937 7938 7804 7939 7972
= 7427 70
refl 403
law 7975
subst 7974 402 7444 7678 7976
subst 7934 7935 7804 7973 7977
refl 404
law 7979
subst 7933 403 7804 7978 7980
subst 7898 7899 7805 7932 7981
refl 405
law 7983
subst 7897 404 7805 7982 7984
subst 7802 7806 7437 7896 7985
refl 406
law 7987
subst 7801 405 7437 7986 7988
subst 7431 7783 7720 7800 7989
subst 7431 7720 7438 7782 7990
subst 7431 7438 408 7719 7991
gen 7992
gen 7993
gen 7994
mp 412 7426 7995
intro 7996
* 1555 5
* 7376 1
s 7999
= 7998 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
= 58 364
imp 8008 89
all 8009
spec 3410 193 883
spec 220 1 883
mp 220 8011 8012
= 113 127
imp 8014 89
all 8015
imp 8016 89
imp 635 186
imp 3238 8018
spec 7071 17 7072
spec 8019 112 8020
+ 193 5
= 8022 17
spec 421 5 883
+ 6 17
= 8025 1
+ 51 13
+ 168 5
= 1 8028
= 8028 1
+ 51 17
+ 8031 5
= 8032 1
+ 51 18
= 8034 216
refl 6924
law 8036
subst 8035 8 13 5638 8037
+ 8031 1
+ 51 25
= 8039 8040
spec 7482 5 7483
spec 8041 1 8042
subst 8033 6924 8027 8038 8043
= 8028 13
= 168 1
+ 5 51
spec 4739 51 4740
+ 17 51
= 1 8049
= 8049 1
+ 5 0
s 8052
+ 17 0
s 8054
= 8055 193
add0 5
law 8057
refl 8053
law 8059
subst 8056 8052 5 8058 8060
addS 5 0
law 8062
subst 8051 8053 6 8061 8063
refl 8047
law 8065
subst 8050 8047 6 8064 8066
subst 8046 8047 5589 8048 8067
refl 7
law 8069
subst 8045 6 5589 8068 8070
subst 8030 7480 8027 8044 8071
subst 8029 7 8027 8072 8070
+ 216 5
spec 7482 1 7483
spec 7481 5 8075
= 8025 42
= 6 1
+ 1 51
spec 15 1 883
spec 14 51 8080
= 1 8047
= 8047 1
+ 1 0
s 8084
= 8053 193
add0 1
law 8087
refl 8085
law 8089
subst 8086 8084 1 8088 8090
addS 1 0
law 8092
subst 8083 8085 193 8091 8093
refl 8079
law 8095
subst 8082 8079 193 8094 8096
subst 8078 8079 216 8081 8097
refl 8022
law 8099
subst 8077 193 216 8098 8100
subst 8026 8074 8027 8076 8101
subst 8026 8027 7 8073 8102
subst 8026 7 17 883 8103
mp 8023 8024 8104
intro 8105
mp 423 8021 8106
mp 8017 8107 883
mp 4761 8013 8108
* 1916 5
s 7347
= 8110 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
* 1555 1
* 1554 1554
* 1554 8120
s 8121
= 8119 8122
imp 8123 89
all 8124
= 216 1554
imp 8126 89
all 8127
imp 8128 89
spec 346 380 883
= 216 568
imp 8131 89
all 8132
imp 8133 89
imp 229 8134
imp 4938 8135
spec 236 168 883
spec 8136 364 8137
mp 4934 8138 4969
mp 3449 8139 883
mp 8129 8130 8140
* 563 690
s 8142
* 8143 5
s 7330
= 8144 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
* 561 17
* 561 1915
* 8153 8154
+ 8155 5
* 1916 8156
= 8157 8111
imp 8158 89
all 8159
imp 8160 89
* 283 5
* 283 1554
* 8162 8163
+ 8164 1
spec 8150 8165 883
* 1555 8165
* 7376 8164
s 8168
= 8167 8169
spec 8159 8164 883
= 8157 1
* 1555 8164
+ 8173 8119
* 1916 8155
+ 8175 8110
= 8176 1
+ 8173 8122
* 1915 1915
* 1915 8179
s 8180
+ 8175 8181
= 8182 1
* 513 8164
s 8184
+ 8173 8185
* 1599 8155
s 8187
+ 8175 8188
= 8189 1
+ 1555 513
* 8191 8164
s 8192
+ 1916 1599
* 8194 8155
s 8195
* 1 8155
s 8197
= 8196 8198
= 1 7346
= 7346 1
+ 283 168
* 8202 512
s 8203
+ 561 283
* 8205 519
s 8206
= 8207 1
+ 1554 513
s 8209
= 1 8194
+ 1916 1
+ 1915 1
s 8213
= 8212 8214
spec 11 1554 883
spec 8215 513 8216
refl 8191
law 8218
subst 8211 8191 8210 8217 8219
= 8207 193
* 8205 1
+ 571 288
= 8222 8223
+ 563 5
* 8225 1
+ 4179 59
= 8226 8227
all 8228
spec 80 283 883
spec 8229 168 8230
spec 8224 512 8231
refl 8204
law 8233
subst 8221 8203 8209 8232 8234
subst 8208 8210 8191 8220 8235
* 1 519
s 8237
= 7346 8238
+ 283 17
s 8240
= 1 8205
addS 283 17
law 8243
refl 8202
law 8245
subst 8242 8202 8241 8244 8246
= 563 193
+ 561 112
= 1 8249
refl 8240
law 8251
subst 8250 8240 127 883 8252
refl 561
law 8254
subst 8248 127 8240 8253 8255
subst 5601 8241 8202 8247 8256
refl 7376
law 8258
subst 8239 561 8202 8257 8259
subst 8201 8204 8191 8236 8260
subst 8200 7376 8191 8261 8259
refl 8193
law 8263
subst 8199 8191 7376 8262 8264
+ 8173 8184
s 8266
+ 8175 8187
s 8268
= 8269 193
= 1 8195
* 8194 1
* 1916 1
* 1599 1
+ 8273 8274
= 8272 8275
+ 8143 5
* 8277 1
* 8143 1
+ 8279 59
= 8278 8280
all 8281
spec 80 1555 883
spec 8282 513 8283
spec 8276 8164 8284
refl 8192
law 8286
subst 8271 8192 8266 8285 8287
refl 8267
law 8289
subst 8270 8266 8192 8288 8290
addS 8173 8184
law 8292
subst 8190 8267 8193 8291 8293
subst 8190 8193 8169 8265 8294
+ 8175 193
= 8182 8296
= 1 8187
= 8187 1
* 168 8162
* 512 8163
* 8300 8301
* 519 8154
* 1 8303
= 8304 8180
* 283 8153
= 1 8306
= 8306 1
* 168 5
* 283 8309
* 283 17
* 561 8311
= 8312 571
refl 8310
law 8314
subst 8313 8309 512 883 8315
+ 7807 6063
+ 6087 8317
+ 5 8318
= 1 8312
= 8312 1
+ 5 6087
* 6232 8322
* 5570 6070
= 8324 1
+ 8322 8317
+ 6070 1
+ 17 7499
= 8327 8328
spec 5328 6087 5329
spec 8329 8317 8330
* 51 8322
* 112 8322
+ 8332 8333
* 51 6070
* 127 6070
+ 8335 8336
= 8337 1
+ 8322 8333
+ 6070 8336
= 8340 8327
= 8336 1
+ 6063 7807
+ 1 6088
= 7467 8344
spec 15 6063 883
spec 8345 7807 8346
* 112 6087
+ 148 8348
* 127 6065
+ 146 8350
= 8351 1
+ 6063 8348
+ 6088 8350
= 8354 7467
= 8350 1
* 5 348
* 17 6058
= 8358 70
refl 8357
law 8360
subst 8359 348 6065 6486 8361
* 6063 17
* 6088 1
* 17 5934
= 8364 8365
spec 7535 112 7536
spec 8366 17 8367
* 148 17
* 146 112
= 8370 6581
refl 8369
law 8372
subst 8371 148 6063 6822 8373
= 1 8370
* 146 1
* 127 70
= 8376 8377
spec 6797 5 6798
spec 8378 17 8379
subst 8375 8369 8348 8380 8373
subst 8356 8369 8363 8374 8381
subst 8356 8363 8357 8368 8382
subst 8356 8357 7807 8362 8383
refl 8353
law 8385
subst 8355 8348 7807 8384 8386
+ 1 8350
= 8351 8388
refl 8349
law 8390
subst 8389 148 6063 6822 8391
subst 8352 8353 8343 8387 8392
* 127 25
+ 146 5934
= 8394 8395
* 364 8
+ 5936 5586
= 8397 8398
all 8399
spec 74 112 883
spec 8400 5 8401
spec 8396 6087 8402
subst 8342 8349 8343 8393 8403
subst 8342 8343 8317 8347 8404
refl 8339
law 8406
subst 8341 8333 8317 8405 8407
+ 1 8336
= 8337 8409
= 8335 1
* 51 6087
+ 719 8412
+ 1524 6868
= 8414 1
+ 5 8412
+ 17 6868
= 8417 25
spec 56 6087 883
refl 8416
law 8420
subst 8418 8412 6087 8419 8421
+ 1 6868
= 8414 8423
refl 8413
law 8425
subst 8424 719 5 6882 8426
subst 8415 8416 8322 8422 8427
spec 6889 6087 6895
subst 8411 8413 8322 8428 8429
refl 8334
law 8431
subst 8410 8332 8322 8430 8432
subst 8338 8339 8326 8408 8433
spec 6990 8322 6991
subst 8325 8334 8326 8434 8435
subst 8325 8326 8319 8331 8436
* 6232 8309
* 5570 8311
= 8439 6988
= 8311 1
* 8031 5
* 6232 17
= 8443 1
+ 719 69
+ 1524 348
= 8446 1
+ 5 69
+ 17 348
= 8449 25
refl 8448
law 8451
subst 8450 69 6087 7708 8452
= 8446 7832
refl 8445
law 8455
subst 8454 719 5 6882 8456
subst 8447 8448 8322 8453 8457
= 6969 6972
spec 5593 17 5594
spec 8459 5 8460
subst 8444 8445 8322 8458 8461
= 8311 7435
= 283 1
spec 3024 51 3025
= 1 6440
= 6440 1
= 6445 193
add0 17
law 8469
refl 8055
law 8471
subst 8468 8054 17 8470 8472
addS 17 0
law 8474
subst 8467 8055 168 8473 8475
refl 8049
law 8477
subst 8466 8049 168 8476 8478
subst 8464 8049 8031 8465 8479
refl 8309
law 8481
subst 8463 168 8031 8480 8482
subst 8441 8442 8322 8462 8483
refl 8438
law 8485
subst 8440 8309 8322 8484 8486
* 1 8311
= 8312 8488
subst 8489 283 6232 6458 8315
subst 8321 8438 8323 8487 8490
subst 8321 8323 8319 8437 8491
subst 8320 8310 8319 8492 8315
+ 5 6063
* 8031 8494
+ 17 6088
* 6232 8496
= 8497 1
+ 6087 7807
+ 8494 8499
+ 6065 7906
+ 8496 8501
= 8502 1
+ 6063 8499
+ 5 8504
+ 6088 8501
+ 17 8506
= 8507 25
= 8506 1
+ 6087 8343
+ 6088 7906
+ 6065 8511
= 8512 7499
refl 8510
law 8514
subst 8513 8343 8317 8347 8515
+ 6088 7499
+ 6065 7467
= 8517 8518
+ 6203 8
+ 6203 1
+ 5 8521
= 8520 8522
all 8523
spec 34 6063 883
spec 8524 6087 8525
spec 8519 7807 8526
subst 8509 8510 8318 8516 8527
refl 8505
law 8529
subst 8508 8504 8318 8528 8530
+ 8496 1
+ 17 7467
= 8532 8533
spec 5328 6063 5329
spec 8534 8499 8535
subst 8503 8505 8319 8531 8536
* 51 8494
* 17 8494
+ 8538 8539
* 51 8496
* 112 8496
+ 8541 8542
= 8543 1
+ 8494 8539
+ 8496 8542
= 8546 8532
= 8542 1
+ 69 7942
* 112 6088
+ 348 8550
= 8551 1
+ 6087 7942
+ 6065 8550
= 8554 7499
= 8550 1
* 6087 112
spec 7573 112 7574
* 348 127
= 8559 5926
refl 7952
law 8561
subst 8560 69 6087 7708 8562
= 1 8559
spec 7850 112 7851
subst 8564 7952 7942 8565 8562
subst 8556 7952 8557 8563 8566
subst 8556 8557 7807 8558 8567
refl 8553
law 8569
subst 8555 7942 7807 8568 8570
+ 1 8550
= 8551 8572
refl 8549
law 8574
subst 8573 69 6087 7708 8575
subst 8552 8553 8499 8571 8576
* 112 25
+ 348 238
= 8578 8579
spec 6291 5 6292
spec 8580 6063 8581
subst 8548 8549 8499 8577 8582
refl 8545
law 8584
subst 8547 8539 8499 8583 8585
+ 1 8542
= 8543 8587
= 8541 1
+ 719 7610
* 51 6088
+ 1524 8591
= 8592 1
+ 5 7610
+ 17 8591
= 8595 25
spec 56 6063 883
refl 8594
law 8598
subst 8596 7610 6063 8597 8599
+ 1 8591
= 8592 8601
refl 8590
law 8603
subst 8602 719 5 6882 8604
subst 8593 8594 8494 8600 8605
spec 6889 6063 6895
subst 8589 8590 8494 8606 8607
refl 8540
law 8609
subst 8588 8538 8494 8608 8610
subst 8544 8545 8500 8586 8611
spec 8459 8494 8460
subst 8498 8540 8500 8612 8613
subst 8498 8500 8319 8537 8614
* 8031 8162
* 6232 8153
= 8617 6969
= 8153 1
* 6232 5
* 5570 17
= 8621 1
+ 719 148
+ 1524 146
= 8624 1
+ 5 148
+ 17 146
= 8627 25
refl 8626
law 8629
subst 8628 148 6063 6822 8630
+ 1 146
= 8624 8632
refl 8623
law 8634
subst 8633 719 5 6882 8635
subst 8625 8626 8494 8631 8636
spec 6990 5 6991
subst 8622 8623 8494 8637 8638
= 8153 7435
refl 8162
law 8641
subst 8640 283 6232 6458 8642
subst 8619 8620 8494 8639 8643
refl 8616
law 8645
subst 8618 8162 8494 8644 8646
* 1 8153
= 8306 8648
refl 8300
law 8650
subst 8649 168 8031 8480 8651
subst 8308 8616 8495 8647 8652
subst 8308 8495 8319 8615 8653
subst 8308 8319 8310 8493 8654
subst 8308 8310 1554 8316 8655
subst 8307 8300 1554 8656 8651
* 1915 1
= 8658 8180
= 1 8303
= 8303 1
* 512 283
* 8662 1554
* 519 561
* 8664 1915
* 1 1915
= 8665 8666
* 519 1
= 8668 8237
spec 66 512 883
spec 8669 283 8670
refl 8663
law 8672
subst 8667 8662 1554 8671 8673
= 1 8665
* 8664 1
* 519 571
= 8676 8677
* 2230 1
* 690 59
= 8679 8680
all 8681
spec 86 512 883
spec 8682 283 8683
spec 8678 1554 8684
subst 8675 8663 8301 8685 8673
subst 8661 8663 8120 8674 8686
refl 8301
law 8688
subst 8660 8301 8120 8687 8689
refl 8121
law 8691
subst 8659 8120 8301 8690 8692
subst 8305 1554 8300 8657 8693
* 8153 1
* 1599 8695
* 8306 8668
= 8696 8697
* 5044 59
* 690 1
* 568 8700
= 8699 8701
all 8702
* 4175 59
* 734 70
= 8704 8705
all 8706
all 8707
spec 354 168 883
spec 8708 512 8709
spec 8703 8162 8710
spec 8698 8163 8711
subst 8299 8302 8121 8694 8712
refl 8184
law 8714
subst 8298 8184 8121 8713 8715
refl 8178
law 8717
subst 8297 8121 8184 8716 8718
subst 8183 8186 8169 8295 8719
+ 8175 1
= 8176 8721
refl 8174
law 8723
subst 8722 8119 8122 883 8724
subst 8177 8178 8169 8720 8725
+ 8155 1
* 1916 8727
+ 8175 8273
= 8728 8729
* 8143 8
+ 8144 8279
= 8731 8732
all 8733
spec 74 1555 883
spec 8734 8164 8735
spec 8730 1 8736
subst 8172 8174 8169 8726 8737
mp 8170 8171 8738
intro 8739
mp 8161 8166 8740
intro 8741
mp 8152 883 8742
intro 8743
gen 8744
mp 8125 8141 8745
intro 8746
dne 8747
mp 8118 883 8748
intro 8749
gen 8750
mp 8010 8109 8751
intro 8752
dne 8753
mp 8007 883 8754
intro 8755
gen 8756
mp 378 883 8757
intro 8758
dne 8759
intro 8760
intro 8761
intro 8762
intro 8763
gen 8764
gen 8765
gen 8766
gen 8767
mp 401 7997 8768
intro 8769
* 6058 69
= 8771 1
* 112 83
* 112 69
* 127 8774
= 8775 1
* 112 6393
* 146 148
= 1 8778
spec 8378 70 8379
refl 350
law 8781
subst 8779 350 8777 8780 8782
= 8775 5934
= 8774 1
* 17 148
= 1 8786
= 8786 1
= 8786 70
refl 6393
law 8790
subst 8789 70 7435 7559 8791
subst 8788 7940 7803 7961 8792
subst 8787 6393 7803 8793 8791
* 17 64
= 8348 1
* 1 69
= 8357 59
refl 8797
law 8799
subst 8798 69 6087 7708 8800
* 7435 5
spec 7551 5 7552
* 70 5
= 8369 7435
refl 8804
law 8806
subst 8805 70 7435 7559 8807
= 1 8369
spec 7534 5 7564
subst 8809 8804 8795 8810 8807
subst 8796 8804 8802 8808 8811
subst 8796 8802 8797 8803 8812
subst 8796 8797 7803 8801 8813
= 8774 238
refl 83
law 8816
subst 8815 59 64 7527 8817
subst 8785 8795 7803 8814 8818
subst 8785 7803 6393 8794 8819
refl 8773
law 8821
subst 8784 83 6393 8820 8822
subst 8776 8777 350 8783 8823
spec 6796 59 6799
subst 8772 8773 350 8824 8825
gen 8826
gen 8827
gen 8828
gen 8829
mp 355 8770 8830
intro 8831
spec 337 1 883
mp 229 8833 883
* 168 1
* 17 7432
s 8836
= 8835 8837
imp 8838 89
all 8839
imp 8840 89
s 59
* 6 8842
= 8843 341
spec 8839 8842 883
s 64
* 193 8846
* 1 1
* 1 8848
s 8849
= 8847 8850
subst 3722 5 193 883 3724
s 6
* 6 5
s 8854
* 8853 8855
= 8856 1
+ 8848 8849
+ 8848 8858
+ 8848 8859
+ 1 8860
+ 1 8861
+ 1 8862
+ 51 8863
+ 51 8864
* 193 193
* 193 8866
s 8867
* 6 6
* 6 8869
s 8870
= 1 8871
= 8871 1
+ 8864 51
+ 339 340
+ 339 8875
+ 339 8876
+ 5 8877
+ 5 8878
+ 5 8879
+ 51 8880
+ 8881 51
= 8882 1
+ 8863 51
+ 51 8884
+ 8880 51
+ 51 8886
= 8887 216
= 8886 1
+ 51 8862
+ 1 8890
spec 6925 8862 6927
+ 8862 51
+ 1 8893
+ 8879 51
+ 5 8895
= 8896 8
= 8895 1
+ 51 8861
+ 1 8899
spec 6925 8861 6927
+ 8861 51
+ 1 8902
+ 8878 51
+ 5 8904
= 8905 8
= 8904 1
+ 51 8860
+ 1 8908
spec 6925 8860 6927
+ 8860 51
+ 1 8911
+ 8877 51
+ 5 8913
= 8914 8
= 8913 1
+ 51 8859
+ 8848 8917
+ 339 216
+ 339 1
+ 51 8920
= 8919 8921
+ 7432 8
+ 7432 1
+ 5 8924
= 8923 8925
all 8926
spec 34 8848 883
spec 8927 51 8928
spec 8922 8859 8929
+ 8859 51
+ 8848 8931
+ 8876 51
+ 339 8933
= 8934 8920
= 8933 1
+ 51 8858
+ 8848 8937
spec 8922 8858 8929
+ 8858 51
+ 8848 8940
+ 8875 51
+ 339 8942
= 8943 8920
= 8942 1
+ 51 8849
+ 8848 8946
spec 8922 8849 8929
+ 8849 51
+ 8848 8949
+ 340 51
+ 339 8951
= 8952 8920
+ 340 1
+ 1 340
= 8954 8955
spec 15 8849 883
spec 8956 51 8957
refl 8950
law 8959
subst 8953 8949 8946 8958 8960
+ 8875 1
+ 339 8954
= 8962 8963
+ 7432 5
+ 8965 1
= 8966 8923
all 8967
spec 23 8848 883
spec 8968 8849 8969
spec 8964 51 8970
subst 8945 8950 8947 8961 8971
subst 8945 8947 8937 8948 8972
refl 8941
law 8974
subst 8944 8940 8937 8973 8975
+ 8876 1
+ 339 8962
= 8977 8978
spec 8968 8858 8969
spec 8979 51 8980
subst 8936 8941 8938 8976 8981
subst 8936 8938 8917 8939 8982
refl 8932
law 8984
subst 8935 8931 8917 8983 8985
+ 8877 1
+ 339 8977
= 8987 8988
spec 8968 8859 8969
spec 8989 51 8990
subst 8916 8932 8918 8986 8991
subst 8916 8918 8908 8930 8992
refl 8912
law 8994
subst 8915 8911 8908 8993 8995
+ 8878 1
+ 5 8987
= 8997 8998
spec 22 8860 5371
spec 8999 51 9000
subst 8907 8912 8909 8996 9001
subst 8907 8909 8899 8910 9002
refl 8903
law 9004
subst 8906 8902 8899 9003 9005
+ 8879 1
+ 5 8997
= 9007 9008
spec 22 8861 5371
spec 9009 51 9010
subst 8898 8903 8900 9006 9011
subst 8898 8900 8890 8901 9012
refl 8894
law 9014
subst 8897 8893 8890 9013 9015
+ 8880 1
+ 5 9007
= 9017 9018
spec 22 8862 5371
spec 9019 51 9020
subst 8889 8894 8891 9016 9021
subst 8889 8891 8864 8892 9022
refl 8885
law 9024
subst 8888 8884 8864 9023 9025
+ 8881 1
+ 51 9017
= 9027 9028
spec 7482 8863 7483
spec 9029 51 9030
subst 8883 8885 8865 9026 9031
s 8864
= 1 8882
+ 8864 0
s 9035
+ 8881 0
s 9037
= 9038 193
add0 8864
law 9040
refl 9036
law 9042
subst 9039 9035 8864 9041 9043
addS 8864 0
law 9045
subst 8883 9036 9033 9044 9046
refl 8874
law 9048
subst 9034 8874 9033 9047 9049
= 8871 193
= 8870 1
+ 1 8848
+ 1 9053
+ 51 9054
* 216 9055
+ 5 339
+ 5 9057
+ 51 9058
* 5589 9059
= 9060 1
+ 1 8859
+ 9055 9062
+ 5 8876
+ 9059 9064
= 9065 1
+ 9054 9062
+ 51 9067
+ 9058 9064
+ 51 9069
= 9070 216
= 9069 1
+ 9053 9062
+ 1 9073
+ 9057 9064
+ 5 9075
= 9076 8
= 9075 1
+ 8848 9062
+ 1 9079
+ 339 9064
+ 5 9081
= 9082 8
+ 339 8
+ 5 8920
= 9084 9085
spec 8927 1 8928
spec 9086 8859 9087
refl 9080
law 9089
subst 9083 9079 8861 9088 9090
+ 9057 1
= 9092 9085
spec 22 8848 5371
spec 9093 9062 9094
subst 9078 9080 8862 9091 9095
refl 9074
law 9097
subst 9077 9073 8862 9096 9098
+ 9058 1
+ 5 9092
= 9100 9101
spec 22 9053 5371
spec 9102 9062 9103
subst 9072 9074 8863 9099 9104
refl 9068
law 9106
subst 9071 9067 8863 9105 9107
+ 9059 1
+ 51 9100
= 9109 9110
spec 7482 9054 7483
spec 9111 9062 9112
subst 9066 9068 8864 9108 9113
* 51 9055
* 1 9055
+ 9115 9116
* 51 9059
* 5 9059
+ 9118 9119
= 9120 1
+ 9055 9116
+ 9059 9119
= 9123 9109
= 9119 1
* 1 9054
+ 52 9126
* 5 9058
+ 5421 9128
= 9129 1
+ 1 9126
+ 5 9128
= 9132 8
= 9128 1
* 1 9053
+ 8848 9135
* 5 9057
+ 339 9137
= 9138 8920
* 5 8
+ 339 59
= 9140 9141
spec 73 1 5475
spec 9142 8848 9143
refl 9136
law 9145
subst 9139 9135 8858 9144 9146
spec 9142 9053 9143
subst 9134 9136 8859 9147 9148
refl 9131
law 9150
subst 9133 9126 8859 9149 9151
+ 1 9128
= 9129 9153
refl 9127
law 9155
subst 9154 52 1 5483 9156
subst 9130 9131 9062 9152 9157
spec 5490 9054 5491
subst 9125 9127 9062 9158 9159
refl 9122
law 9161
subst 9124 9116 9062 9160 9162
+ 1 9119
= 9120 9164
= 9118 1
* 51 9054
+ 7607 9167
* 51 9058
+ 7607 9169
= 9170 1
+ 51 9167
+ 51 9169
= 9173 216
= 9169 1
* 51 9053
+ 55 9176
* 51 9057
+ 719 9178
= 9179 1
+ 1 9176
+ 5 9178
= 9182 8
= 9178 1
* 51 8848
+ 55 9185
* 51 339
+ 719 9187
= 9188 1
+ 1 9185
+ 5 9187
= 9191 8
spec 56 8848 883
refl 9190
law 9194
subst 9192 9185 8848 9193 9195
+ 1 9187
= 9188 9197
refl 9186
law 9199
subst 9198 55 1 5993 9200
subst 9189 9190 9053 9196 9201
spec 6893 1 6894
spec 6892 8848 9203
subst 9184 9186 9053 9202 9204
refl 9181
law 9206
subst 9183 9176 9053 9205 9207
+ 1 9178
= 9179 9209
refl 9177
law 9211
subst 9210 55 1 5993 9212
subst 9180 9181 9054 9208 9213
spec 6892 9053 9203
subst 9175 9177 9054 9214 9215
refl 9172
law 9217
subst 9174 9167 9054 9216 9218
+ 1 9169
= 9170 9220
refl 9168
law 9222
subst 9221 7607 51 7622 9223
subst 9171 9172 9055 9219 9224
spec 7629 9054 7630
subst 9166 9168 9055 9225 9226
refl 9117
law 9228
subst 9165 9115 9055 9227 9229
subst 9121 9122 9063 9163 9230
spec 5593 1 5594
spec 5592 9055 9232
subst 9061 9117 9063 9231 9233
subst 9061 9063 8864 9114 9234
* 216 8866
* 5589 8869
= 9237 5590
= 8869 1
* 216 216
* 5589 5589
= 9241 1
+ 216 9053
spec 7481 9053 8075
* 1 216
+ 7627 9245
* 51 5589
* 5 5589
+ 9247 9248
= 9249 1
+ 216 9245
+ 5589 9248
= 9252 7480
= 9248 1
+ 52 8848
+ 5421 339
+ 1 339
= 9256 9257
refl 9255
law 9259
subst 9258 52 1 5483 9260
spec 5490 1 5491
subst 9254 9255 9053 9261 9262
refl 9251
law 9264
subst 9253 9245 9053 9263 9265
+ 1 9248
= 9249 9267
= 9247 1
+ 7607 719
= 9270 1
+ 51 55
+ 51 719
= 9273 216
refl 9272
law 9275
subst 9274 55 1 5993 9276
+ 1 719
= 9270 9278
refl 7628
law 9280
subst 9279 7607 51 7622 9281
subst 9271 9272 216 9277 9282
spec 7629 1 7630
subst 9269 7628 216 9283 9284
refl 9246
law 9286
subst 9268 7627 216 9285 9287
subst 9250 9251 9243 9266 9288
spec 5592 216 9232
subst 9242 9246 9243 9289 9290
subst 9242 9243 9055 9244 9291
* 216 193
* 5589 6
= 9294 5590
refl 9293
law 9296
subst 9295 193 216 8098 9297
* 1 6
= 8869 9299
refl 8866
law 9301
subst 9300 193 216 8098 9302
subst 9239 9293 9240 9298 9303
subst 9239 9240 9055 9292 9304
refl 9236
law 9306
subst 9238 8866 9055 9305 9307
* 1 8869
= 8870 9309
refl 8867
law 9311
subst 9310 193 216 8098 9312
subst 9052 9236 9056 9308 9313
subst 9052 9056 8864 9235 9314
refl 8868
law 9316
subst 9051 8867 8864 9315 9317
subst 8873 9033 8874 9050 9318
subst 8873 8874 8865 9032 9319
subst 8872 8868 8865 9320 9317
+ 51 216
+ 51 9053
* 9322 9323
+ 51 5589
+ 51 9057
* 9325 9326
= 9327 1
+ 1 9062
+ 51 9329
+ 9323 9330
+ 5 9064
+ 51 9332
+ 9326 9333
= 9334 1
+ 9053 9330
+ 51 9336
+ 9057 9333
+ 51 9338
= 9339 216
= 9338 1
+ 8848 9330
+ 1 9342
+ 339 9333
+ 5 9344
= 9345 8
= 9344 1
+ 8848 9329
+ 51 9348
+ 339 9332
+ 51 9350
= 9351 216
= 9350 1
spec 9086 9062 9087
subst 9353 9080 8862 9091 9354
refl 9349
law 9356
subst 9352 9348 8862 9355 9357
spec 8922 9329 8929
subst 9347 9349 8890 9358 9359
refl 9343
law 9361
subst 9346 9342 8890 9360 9362
spec 9093 9330 9094
subst 9341 9343 8891 9363 9364
subst 9341 8891 8864 8892 9365
refl 9337
law 9367
subst 9340 9336 8864 9366 9368
+ 9326 1
+ 51 9092
= 9370 9371
spec 7482 9053 7483
spec 9372 9330 9373
subst 9335 9337 8865 9369 9374
* 51 9323
* 216 9323
+ 9376 9377
* 51 9326
* 5589 9326
+ 9379 9380
= 9381 1
+ 9323 9377
+ 9326 9380
= 9384 9370
= 9380 1
+ 1 8858
+ 9323 9387
+ 5 8875
+ 9326 9389
= 9390 1
+ 9053 9387
+ 51 9392
+ 9057 9389
+ 51 9394
= 9395 216
= 9394 1
+ 8848 9387
+ 1 9398
+ 339 9389
+ 5 9400
= 9401 8
spec 9086 8858 9087
refl 9399
law 9404
subst 9402 9398 9062 9403 9405
spec 9093 9387 9094
subst 9397 9399 9329 9406 9407
refl 9393
law 9409
subst 9396 9392 9329 9408 9410
spec 9372 9387 9373
subst 9391 9393 9330 9411 9412
* 1 9323
+ 9376 9414
* 5 9326
+ 9379 9416
= 9417 1
+ 9323 9414
+ 9326 9416
= 9420 9370
= 9416 1
+ 52 9135
+ 5421 9137
= 9424 1
+ 1 9135
+ 5 9137
= 9427 8
refl 9426
law 9429
subst 9428 9135 8858 9144 9430
+ 1 9137
= 9424 9432
refl 9423
law 9434
subst 9433 52 1 5483 9435
subst 9425 9426 9387 9431 9436
spec 5490 9053 5491
subst 9422 9423 9387 9437 9438
refl 9419
law 9440
subst 9421 9414 9387 9439 9441
+ 1 9416
= 9417 9443
= 9379 1
+ 7607 9176
+ 7607 9178
= 9447 1
+ 51 9176
+ 51 9178
= 9450 216
refl 9449
law 9452
subst 9451 9176 9053 9205 9453
= 9447 9209
refl 9446
law 9456
subst 9455 7607 51 7622 9457
subst 9448 9449 9323 9454 9458
spec 7629 9053 7630
subst 9445 9446 9323 9459 9460
refl 9415
law 9462
subst 9444 9376 9323 9461 9463
subst 9418 9419 9388 9442 9464
spec 5592 9323 9232
subst 9386 9415 9388 9465 9466
subst 9386 9388 9330 9413 9467
refl 9383
law 9469
subst 9385 9377 9330 9468 9470
+ 1 9380
= 9381 9472
refl 9378
law 9474
subst 9473 9376 9323 9461 9475
subst 9382 9383 9331 9471 9476
* 9325 1
+ 55 5590
= 9478 9479
spec 5593 216 5594
spec 9480 9323 9481
subst 9328 9378 9331 9477 9482
subst 9328 9331 8865 9375 9483
* 193 1
s 9485
* 9322 9486
* 9325 8855
= 9488 9478
= 8855 1
+ 9053 51
+ 9057 51
= 9492 1
+ 51 8848
+ 1 9494
spec 6925 8848 6927
+ 8848 51
+ 1 9497
+ 339 51
+ 5 9499
= 9500 8
= 8920 9257
spec 15 8848 883
spec 9502 51 9503
refl 9498
law 9505
subst 9501 9497 9494 9504 9506
spec 9093 51 9094
subst 9493 9498 9495 9507 9508
subst 9493 9495 9323 9496 9509
s 9053
= 1 9492
+ 9053 0
s 9513
+ 9057 0
s 9515
= 9516 193
add0 9053
law 9518
refl 9514
law 9520
subst 9517 9513 9053 9519 9521
addS 9053 0
law 9523
subst 9493 9514 9511 9522 9524
refl 9491
law 9526
subst 9512 9491 9511 9525 9527
= 8855 193
= 8854 1
* 216 1
* 5589 5
= 9532 1
+ 55 8848
+ 719 339
= 9535 9257
refl 9534
law 9537
subst 9536 55 1 5993 9538
spec 5592 1 9232
subst 9533 9534 9053 9539 9540
= 8854 64
refl 9485
law 9543
subst 9542 193 216 8098 9544
subst 9530 9531 9053 9541 9545
refl 9486
law 9547
subst 9529 9485 9053 9546 9548
subst 9490 9511 9491 9528 9549
subst 9490 9491 9323 9510 9550
refl 9487
law 9552
subst 9489 9486 9323 9551 9553
* 1 8855
= 8856 9555
s 193
= 8853 1
+ 216 51
+ 5589 51
= 9560 1
+ 51 8079
+ 51 8047
= 9563 216
refl 9562
law 9565
subst 9564 8079 216 8081 9566
spec 7481 51 8075
subst 9561 9562 9322 9567 9568
s 216
= 1 9560
+ 216 0
s 9572
+ 5589 0
s 9574
= 9575 193
add0 216
law 9577
refl 9573
law 9579
subst 9576 9572 216 9578 9580
addS 216 0
law 9582
subst 9561 9573 9570 9581 9583
refl 9559
law 9585
subst 9571 9559 9570 9584 9586
= 8853 193
refl 9557
law 9589
subst 9588 193 216 8098 9590
subst 9558 9570 9559 9587 9591
subst 9558 9559 9322 9569 9592
* 9557 9486
refl 9594
law 9595
subst 9556 9557 9322 9593 9596
subst 8857 9487 9324 9554 9597
subst 8857 9324 8865 9484 9598
subst 8857 8865 8868 9321 9599
subst 8851 193 5 8852 9600
mp 8844 8845 9601
intro 9602
mp 8841 883 9603
intro 9604
gen 9605
mp 196 8834 9606
intro 9607
dne 9608
intro 9609
gen 9610
mp 347 8832 9611
intro 9612
spec 198 1 883
= 0 1
imp 9615 89
imp 229 9616
spec 189 0 883
spec 9617 1 9618
mp 229 9619 883
subst 2139 1 0 883 2141
mp 9615 9620 9621
intro 9622
mp 192 9614 9623
intro 9624
gen 9625
mp 338 9613 9626
intro 9627
imp 316 89
all 9629
= 3984 17
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 616 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
* 193 5
spec 300 9641 883
spec 9640 17 9642
imp 624 89
all 9644
imp 9645 89
spec 9644 1 883
imp 3991 624
* 381 1
+ 9649 5
= 9650 512
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 1126 9655
imp 9656 89
imp 9657 1135
all 9658
= 309 519
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 307 9664
imp 9665 89
= 519 318
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 307 9671
imp 9672 89
imp 9666 9673
all 9674
all 9675
spec 329 112 883
spec 9676 17 9677
spec 9659 5 9678
spec 9648 1 9679
mp 316 9680 883
mp 325 9647 9681
intro 9682
mp 9646 883 9683
intro 9684
gen 9685
mp 9630 9643 9686
intro 9687
dne 9688
gen 9689
gen 9690
gen 9691
mp 336 9628 9692
intro 9693
mp 315 883 4114
intro 9695
dne 9696
mp 307 883 9697
mp 313 883 883
intro 9699
intro 9700
mp 315 883 9701
intro 9702
dne 9703
spec 464 1 883
= 364 1
= 1 4127
subst 9707 309 127 883 4138
subst 9706 309 318 4139 9708
mp 319 9705 9709
intro 9710
mp 466 883 9711
intro 9712
gen 9713
mp 312 9704 9714
intro 9715
dne 9716
mp 322 9698 9717
intro 9718
intro 9719
gen 9720
gen 9721
gen 9722
gen 9723
mp 330 9694 9724
intro 9725
= 289 168
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 287 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 299 9736
all 9737
= 7 168
imp 9739 89
all 9740
imp 9741 89
+ 8835 5
= 9743 0
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 9742 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
ind 299
+ 58 0
= 9755 0
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 220 9760
imp 9761 89
spec 9751 0 883
mp 220 883 8012
* 193 0
+ 9765 0
= 9766 0
spec 9757 0 883
* 6 0
+ 9769 0
= 9770 1
mul0 193
law 9772
add0 9765
law 9774
subst 9771 9765 0 9773 9775
mp 9767 9768 9776
intro 9777
mp 9759 9764 9778
intro 9779
mp 9762 9763 9780
intro 9781
mp 9753 9754 9782
+ 571 5
= 9784 283
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 7094 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
mp 293 883 883
intro 9795
intro 9796
mp 295 883 9797
intro 9798
dne 9799
+ 4179 5
= 9801 561
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 7189 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
= 6 283
imp 9812 89
s 168
+ 9814 1
= 9815 561
imp 9816 89
all 9817
imp 9818 89
+ 571 168
= 9820 283
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 9819 9825
imp 9826 89
spec 9809 6 883
imp 8046 89
= 1972 5
imp 9830 89
all 9831
imp 9832 89
imp 9829 9833
imp 3309 9834
spec 210 6 883
spec 9835 283 9836
mp 3259 9837 883
mp 9813 9838 883
mp 9819 883 9839
+ 288 6
= 9841 168
spec 9822 1 883
+ 568 168
= 9844 1
s 289
s 4161
= 9847 193
refl 9846
law 9849
subst 9848 289 17 883 9850
addS 288 5
law 9852
subst 9845 9846 168 9851 9853
mp 9842 9843 9854
intro 9855
mp 9824 9840 9856
intro 9857
mp 9827 9828 9858
intro 9859
mp 9811 883 9860
intro 9861
+ 571 0
= 9863 283
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 4938 9868
imp 9869 89
spec 9809 0 883
spec 220 112 883
mp 4938 883 9872
* 283 193
+ 9874 0
= 9875 168
spec 9865 193 883
+ 4609 0
= 9878 1
+ 288 283
= 4449 1
+ 64 1
+ 64 168
= 9882 9883
= 1 561
= 1 168
refl 6
law 9887
subst 9886 6 283 883 9888
refl 283
law 9890
subst 9885 283 6 9889 9891
+ 58 6
refl 9893
law 9894
subst 9884 6 283 9892 9895
subst 9881 9841 168 9854 9896
mulS 283 1
law 9898
add0 9874
law 9900
subst 9879 9874 9880 9899 9901
subst 9879 9880 168 9897 9902
mp 9876 9877 9903
intro 9904
mp 9867 9873 9905
intro 9906
mp 9870 9871 9907
intro 9908
mp 9811 883 9909
intro 9910
mp 9813 9862 9911
intro 9912
dne 9913
mp 9811 883 9914
intro 9915
gen 9916
mp 292 9800 9917
intro 9918
dne 9919
intro 9920
mp 295 883 4338
intro 9922
dne 9923
mp 287 9921 9924
mp 9794 883 9925
intro 9926
gen 9927
mp 298 883 9928
intro 9929
dne 9930
intro 9931
gen 9932
mp 9738 9783 9933
gen 9934
mp 301 9726 9935
intro 9936
= 8 283
imp 9938 89
all 9939
imp 9940 89
imp 9941 268
imp 229 9942
all 9943
imp 9944 272
imp 9945 89
imp 9946 89
imp 229 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 280 9952
all 9953
= 8 0
imp 9955 89
all 9956
imp 9957 89
imp 9958 268
imp 229 9959
all 9960
imp 9961 200
imp 9962 89
imp 9963 89
imp 229 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
ind 280
= 59 168
imp 9971 89
all 9972
imp 9973 89
imp 9958 9974
imp 229 9975
all 9976
imp 102 89
imp 9977 9978
imp 9979 89
imp 9980 89
imp 220 9981
imp 9982 89
spec 9967 193 883
= 216 0
imp 9985 89
all 9986
imp 9987 89
spec 181 0 883
imp 108 229
imp 225 9990
all 9991
spec 125 51 883
spec 9992 1 9993
spec 9991 0 9994
mp 229 9995 883
mp 9958 9996 883
mp 9988 9989 9997
intro 9998
dne 9999
intro 10000
intro 10001
gen 10002
mp 9977 883 10003
mp 102 10004 3966
intro 10005
mp 9980 9764 10006
intro 10007
mp 9983 9984 10008
intro 10009
mp 9969 9970 10010
= 8 561
imp 10012 89
all 10013
imp 10014 89
imp 10015 268
imp 229 10016
all 10017
imp 635 89
imp 10018 10019
imp 10020 89
imp 10021 89
imp 229 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
* 5 168
= 216 10028
imp 10029 89
all 10030
imp 10031 89
* 17 283
= 59 10033
imp 10034 89
all 10035
imp 10036 89
imp 9941 10037
imp 229 10038
all 10039
= 113 10028
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 10040 10045
imp 10046 89
imp 10047 89
imp 10032 10048
imp 10049 89
spec 10025 9299 883
= 216 168
imp 10052 89
all 10053
imp 10054 89
spec 236 1 883
spec 235 6 10056
mp 229 10057 883
spec 220 5 883
mp 10055 10058 10059
mp 10032 883 10060
imp 9886 89
= 70 112
imp 10063 89
all 10064
imp 10065 89
= 70 148
imp 10067 89
all 10068
imp 10069 89
imp 10066 10070
spec 249 1 883
spec 248 5 10072
spec 10071 168 10073
imp 363 416
imp 229 10075
spec 10076 1 883
mp 229 10077 883
spec 251 17 2091
spec 209 168 2089
mp 9941 10080 883
mp 10062 10081 883
mp 287 10079 10082
mp 264 10078 10083
mp 268 10074 10084
mp 10037 883 10085
intro 10086
= 64 10028
spec 10035 5 883
= 7435 10033
subst 2139 1 168 883 2141
* 1 283
= 288 10092
spec 66 168 883
spec 10093 5 10094
subst 10090 168 1 10091 10095
mp 10088 10089 10096
intro 10097
mp 10037 883 10098
intro 10099
mp 10062 10087 10100
intro 10101
dne 10102
intro 10103
intro 10104
gen 10105
mp 10040 883 10106
= 8 10028
imp 10108 89
all 10109
imp 10110 89
spec 3016 1 3017
spec 4879 9299 10112
mp 121 10113 883
spec 259 1 883
spec 258 6 10115
mp 10055 10116 10059
mp 10111 10114 10117
mp 10044 10107 10118
intro 10119
mp 10047 10061 10120
intro 10121
mp 10050 10051 10122
intro 10123
intro 10124
mp 121 883 883
intro 10126
intro 10127
mp 273 883 10128
intro 10129
dne 10130
mp 121 10125 10131
intro 10132
mp 271 883 883
intro 10134
intro 10135
mp 273 883 10136
intro 10137
dne 10138
mp 271 10133 10139
intro 10140
mp 274 883 883
intro 10142
intro 10143
mp 276 883 10144
intro 10145
dne 10146
mp 274 10141 10147
intro 10148
mp 276 883 3216
intro 10150
dne 10151
mp 229 10149 10152
intro 10153
mp 277 10154 883
mp 10027 883 10155
intro 10156
gen 10157
mp 279 883 10158
intro 10159
dne 10160
intro 10161
gen 10162
mp 9954 10011 10163
gen 10164
mp 282 9937 10165
intro 10166
+ 5424 1
= 10168 69
imp 10169 89
all 10170
imp 10171 89
= 25 5424
imp 10173 89
all 10174
imp 10175 89
= 113 6277
imp 10177 89
all 10178
imp 10179 89
+ 6277 1
= 10181 5
imp 10182 89
all 10183
imp 10184 89
imp 10185 121
imp 10180 10186
spec 4880 5421 4881
spec 10187 59 10188
= 5 5421
spec 4720 5421 4721
= 1 5424
refl 5421
law 10193
subst 10192 5421 5 5447 10194
mp 10190 10191 10195
mp 10176 10189 10196
= 10181 148
imp 10198 89
all 10199
imp 10200 89
imp 229 10201
imp 7120 10202
= 147 6288
imp 10204 89
all 10205
imp 10206 89
imp 108 10207
imp 4930 10208
all 10209
= 2715 112
imp 10211 89
all 10212
imp 10213 89
* 364 17
+ 10215 1
= 10216 148
imp 10217 89
all 10218
imp 10219 89
imp 108 10220
imp 10214 10221
all 10222
all 10223
spec 157 5 883
spec 10224 5 10225
spec 10210 51 10226
spec 10203 1 10227
mp 3251 10228 3253
mp 229 10229 883
mp 10172 10197 10230
intro 10231
gen 10232
gen 10233
mp 260 10167 10234
intro 10235
+ 8049 1
= 10237 8047
imp 10238 89
all 10239
imp 10240 89
= 6155 18
imp 10242 89
all 10243
imp 10244 89
imp 10245 4877
all 10246
spec 166 5 883
spec 10247 1 10248
spec 164 51 10249
= 169 8047
imp 10251 89
all 10252
imp 10253 89
= 10237 168
imp 10255 89
all 10256
imp 10257 89
+ 6440 1
= 10259 283
imp 10260 89
all 10261
imp 10262 89
= 10259 5
imp 10264 89
all 10265
imp 10266 89
imp 3309 10267
imp 10263 10268
+ 5602 1
= 10270 17
imp 10271 89
all 10272
imp 10273 89
= 10270 5
imp 10275 89
all 10276
imp 10277 89
imp 108 10278
imp 10274 10279
all 10280
spec 125 8047 883
spec 10281 6 10282
spec 10269 8079 10283
= 8047 6
imp 8051 10267
spec 110 8047 883
spec 10286 6 10287
subst 9886 6 5589 8068 9888
subst 8051 5589 6 10289 8048
mp 10285 10288 10290
mp 10258 10284 10291
= 7 8047
imp 10293 89
all 10294
imp 10295 89
= 665 168
imp 10297 89
all 10298
imp 10299 89
imp 186 3309
imp 10300 10301
spec 3318 193 3319
spec 10302 8079 10303
mp 173 10304 883
= 193 8079
imp 8078 186
spec 110 193 883
spec 10307 8079 10308
subst 8082 8079 216 8081 8096
subst 8078 216 8079 10310 8098
mp 10306 10309 10311
mp 10296 10305 10312
mp 10254 10292 10313
mp 10241 10250 10314
intro 10315
gen 10316
gen 10317
mp 253 10236 10318
intro 10319
= 5934 348
imp 10321 89
all 10322
imp 10323 89
* 112 64
= 10325 69
spec 10322 64 883
* 127 6087
= 10328 1
* 238 5
* 6288 17
= 10331 7435
refl 10330
law 10333
subst 10332 238 17 883 10334
= 1 10331
spec 6797 1 6798
spec 6323 5 10337
subst 10336 10330 10325 10338 10334
subst 10329 10330 69 10335 10339
mp 10326 10327 10340
intro 10341
mp 10324 883 10342
intro 10343
gen 10344
mp 241 883 10345
intro 10346
dne 10347
intro 10348
gen 10349
gen 10350
gen 10351
mp 250 10320 10352
intro 10353
+ 7607 1
= 10355 69
imp 10356 89
all 10357
imp 10358 89
= 216 7607
imp 10360 89
all 10361
imp 10362 89
= 10355 5
imp 10364 89
all 10365
imp 10366 89
imp 10367 229
imp 10363 10368
spec 9992 7607 9993
spec 10369 59 10370
= 51 7607
= 51 1
imp 10373 229
spec 110 51 883
spec 10374 7607 10375
= 1 7607
refl 7607
law 10378
subst 10377 7607 51 7622 10379
mp 10372 10376 10380
mp 10363 10371 10381
= 10355 148
imp 10383 89
all 10384
imp 10385 89
imp 229 10386
imp 493 10387
= 4949 6288
imp 10389 89
all 10390
imp 10391 89
imp 108 10392
imp 359 10393
all 10394
spec 4964 5 4965
spec 10395 51 10396
spec 10388 1 10397
mp 225 10398 883
mp 229 10399 883
mp 10359 10382 10400
intro 10401
intro 10402
gen 10403
gen 10404
mp 237 10354 10405
intro 10406
imp 97 220
spec 175 0 883
spec 10408 1 10409
mp 97 10410 7076
gen 10411
mp 221 10407 10412
intro 10413
spec 3318 1 3319
spec 7070 5 10415
spec 3691 1 3692
mp 108 10417 883
mp 187 10418 883
mp 186 10416 10419
mp 204 10420 883
mp 3300 3301 10421
intro 10422
dne 10423
intro 10424
intro 10425
gen 10426
gen 10427
mp 215 10414 10428
intro 10429
mp 192 9614 883
= 562 112
imp 10432 89
all 10433
imp 10434 89
spec 10433 1 883
+ 561 5
= 10437 1
= 1 133
refl 135
law 10440
subst 10439 135 17 883 10441
subst 5239 17 135 10442 5246
= 10437 128
+ 51 3023
+ 112 193
+ 127 6
= 1 10447
= 10447 1
+ 112 216
+ 127 5589
= 10451 1
+ 51 113
+ 51 2820
= 10454 216
spec 5827 1 5828
refl 10453
law 10457
subst 10455 113 3023 10456 10458
+ 127 216
+ 51 128
= 10460 10461
spec 5839 51 5840
spec 10462 1 10463
subst 10452 10453 10445 10459 10464
= 10447 128
refl 10446
law 10467
subst 10466 193 216 8098 10468
subst 10449 10450 10445 10465 10469
subst 10448 10446 10445 10470 10468
+ 6232 1
+ 5570 5
= 10473 1
+ 5570 1
= 10475 10461
spec 7482 112 7483
spec 10476 1 10477
subst 10474 10453 10445 10459 10478
= 10437 13
refl 665
law 10481
subst 10480 283 6232 6458 10482
subst 10438 10472 10445 10479 10483
subst 10438 10445 10446 10471 10484
subst 10444 193 5 8852 10485
subst 10438 135 17 10443 10486
mp 7065 10436 10487
intro 10488
mp 10435 883 10489
intro 10490
gen 10491
mp 196 10431 10492
intro 10493
dne 10494
mp 7068 883 10495
intro 10496
= 112 1
= 112 113
= 1 6444
refl 8054
law 10501
subst 10500 8054 17 8470 10502
subst 10499 0 1 9621 10503
subst 10498 25 5 883 10504
mp 37 883 10505
intro 10506
dne 10507
mp 7068 883 10508
intro 10509
mp 192 10497 10510
intro 10511
dne 10512
mp 7068 883 10513
intro 10514
gen 10515
mp 107 883 10516
intro 10517
dne 10518
intro 10519
intro 10520
gen 10521
gen 10522
mp 211 10430 10523
intro 10524
imp 186 89
= 8 168
imp 10527 89
all 10528
imp 10529 89
imp 10526 10530
all 10531
imp 206 10532
all 10533
imp 97 89
imp 10535 9958
all 10536
ind 206
mp 97 883 7076
intro 10539
dne 10540
intro 10541
gen 10542
mp 10537 10538 10543
= 25 283
imp 10545 89
all 10546
imp 10547 89
spec 175 1 883
spec 174 17 10549
imp 10019 363
spec 10551 1 883
= 562 6
imp 10553 89
all 10554
imp 10555 89
imp 635 10556
spec 175 17 883
spec 10557 1 10558
mp 121 10559 883
subst 2020 193 5 8852 10560
mp 7068 883 10561
intro 10562
mp 272 10552 10563
mp 264 10550 10564
subst 10015 193 5 8852 10565
mp 10548 883 10566
intro 10567
gen 10568
mp 196 10431 10569
intro 10570
dne 10571
mp 10530 883 10572
intro 10573
spec 97 6 883
subst 9941 0 1 9621 10575
mp 10530 883 10576
intro 10577
mp 192 10574 10578
intro 10579
dne 10580
intro 10581
gen 10582
intro 10583
gen 10584
mp 10534 10544 10585
mp 207 10525 10586
intro 10587
= 193 0
imp 10589 89
= 6 193
imp 10591 89
all 10592
imp 10593 89
imp 10590 10594
imp 198 10595
all 10596
= 0 0
imp 10598 89
= 0 193
imp 10600 89
all 10601
imp 10602 89
imp 10599 10603
ind 198
refl 0
law 10606
mp 10598 883 10607
intro 10608
dne 10609
intro 10610
mp 10604 10605 10611
= 193 193
spec 10592 1 883
refl 193
law 10615
mp 10613 10614 10616
intro 10617
intro 10618
intro 10619
gen 10620
mp 10597 10612 10621
mp 199 10588 10622
intro 10623
mp 186 10416 883
spec 110 1 883
spec 109 5 10626
subst 3722 5 1 883 3724
mp 2139 10627 10628
mp 204 10625 10629
mp 3300 3301 10630
intro 10631
intro 10632
gen 10633
gen 10634
mp 190 10624 10635
intro 10636
nz 1
law 10638
+ 5 193
= 10640 8052
+ 1 6
= 10642 8084
= 6 0
imp 10643 10644
+ 1 168
= 10646 13
= 168 5
imp 10647 10648
all 10649
spec 46 193 883
spec 10650 0 10651
spec 10645 5 10652
+ 17 6
= 10654 1
= 1 8054
refl 8052
law 10657
subst 10656 8052 5 8058 10658
subst 8030 5 8052 10659 883
+ 17 5589
= 10661 1
+ 17 216
= 10663 8040
spec 5680 51 5681
spec 10664 1 10665
subst 10662 6924 8027 8038 10666
= 10654 25
refl 10640
law 10669
subst 10668 193 216 8098 10670
subst 10655 6923 8027 10667 10671
subst 10655 8027 7 8073 10672
subst 10655 7 8052 10660 10673
mp 10641 10653 10674
mp 10589 10639 10675
mp 89 883 10676
intro 10677
gen 10678
mp 179 883 10679
intro 10680
dne 10681
intro 10682
gen 10683
mp 182 10637 10684
intro 10685
spec 10298 1 883
+ 283 5
= 10688 193
= 1 135
refl 25
law 10691
subst 10690 25 5 883 10692
subst 3722 5 25 10693 3724
= 10688 1
+ 51 42
s 25
s 135
= 1 10698
= 10698 1
+ 42 51
+ 5 112
+ 10702 51
= 10703 1
+ 1 8031
spec 6925 17 6927
+ 1 8049
+ 5 6440
= 10708 8
refl 10707
law 10710
subst 10709 8049 8031 8465 10711
+ 10702 1
= 10713 5678
spec 22 17 5371
spec 10714 51 10715
subst 10704 10707 10705 10712 10716
subst 10704 10705 10696 10706 10717
s 42
= 1 10703
+ 42 0
s 10721
+ 10702 0
s 10723
= 10724 193
add0 42
law 10726
refl 10722
law 10728
subst 10725 10721 42 10727 10729
addS 42 0
law 10731
subst 10704 10722 10719 10730 10732
refl 10701
law 10734
subst 10720 10701 10719 10733 10735
= 10698 193
spec 3024 1 3025
refl 10697
law 10739
subst 10737 25 42 10738 10740
subst 10700 10719 10701 10736 10741
subst 10700 10701 10696 10718 10742
subst 10699 10697 10696 10743 10740
+ 6232 5
= 10745 1
+ 51 135
= 10747 216
refl 8040
law 10749
subst 10748 25 42 10738 10750
= 10472 10453
spec 7482 17 7483
spec 10752 1 10753
subst 10746 8040 10696 10751 10754
= 10688 13
refl 169
law 10757
subst 10756 168 8031 8480 10758
subst 10695 8039 10696 10755 10759
subst 10695 10696 10697 10744 10760
subst 10689 25 5 10694 10761
mp 170 10687 10762
intro 10763
mp 10300 883 10764
intro 10765
gen 10766
mp 107 883 10767
intro 10768
dne 10769
intro 10770
gen 10771
gen 10772
mp 176 10686 10773
intro 10774
spec 130 1 883
+ 113 5
= 10777 18
= 6155 113
= 2820 112
imp 10779 10780
= 2662 8
= 2661 5
imp 10782 10783
all 10784
spec 40 113 883
spec 10785 17 10786
spec 10781 5 10787
+ 2820 17
= 10789 1
+ 1 10702
+ 133 5
= 1 10792
= 10792 1
+ 17 127
+ 10795 5
= 10796 1
+ 5 3023
spec 32 112 5696
+ 17 2820
= 10800 25
refl 5678
law 10802
subst 10801 113 3023 10456 10803
+ 10795 1
+ 17 128
= 10805 10806
spec 5328 112 5329
spec 10807 1 10808
subst 10797 5678 10798 10804 10809
subst 10797 10798 10791 10799 10810
= 10792 13
spec 5827 5 5828
refl 159
law 10814
subst 10812 135 10702 10813 10815
subst 10794 10713 10791 10811 10816
subst 10793 159 10791 10817 10815
+ 3023 5
+ 5 127
+ 10820 17
= 10821 1
+ 1 135
+ 5 133
= 10824 8
refl 10823
law 10826
subst 10825 135 10702 10813 10827
+ 10820 1
= 10829 5848
spec 22 112 5371
spec 10830 5 10831
subst 10822 10823 10791 10828 10832
= 10789 42
refl 10777
law 10835
subst 10834 113 3023 10456 10836
subst 10790 10819 10791 10833 10837
subst 10790 10791 159 10818 10838
subst 10790 159 18 883 10839
mp 10778 10788 10840
mp 114 10776 10841
intro 10842
mp 132 883 10843
intro 10844
gen 10845
mp 162 883 10846
intro 10847
dne 10848
intro 10849
gen 10850
gen 10851
gen 10852
mp 167 10775 10853
intro 10854
* 364 112
+ 10856 1
= 10857 146
imp 10858 89
all 10859
imp 10860 89
* 512 127
+ 10862 1
= 10863 10856
imp 10864 89
all 10865
imp 10866 89
+ 6063 5934
+ 10856 10868
= 10869 146
spec 10865 10868 883
+ 6088 64
+ 10862 10872
= 10873 6581
= 1 5209
refl 475
law 10876
subst 10875 475 127 883 10877
subst 4129 127 475 10878 4131
* 5209 5
+ 6088 10880
+ 10862 10881
* 5209 1
= 10882 10883
= 1 2820
refl 113
law 10886
subst 10885 113 17 883 10887
subst 5239 17 113 10888 5246
= 10882 1
+ 6063 6203
+ 5252 10891
+ 64 10892
* 475 113
* 5209 2820
= 1 10895
= 10895 1
+ 5 364
* 10898 3023
+ 17 512
* 10900 10820
= 10901 1
+ 64 6063
+ 5252 6203
+ 10903 10904
+ 6087 6088
* 127 512
+ 5271 10907
+ 10906 10908
= 10909 1
+ 6063 10904
+ 64 10911
+ 6088 10908
+ 6087 10913
= 10914 6106
+ 6088 5298
+ 5271 7467
= 10916 10917
spec 8524 5252 8525
spec 10918 6203 10919
refl 10912
law 10921
subst 10915 10911 10892 10920 10922
+ 10906 1
+ 6087 7467
= 10924 10925
spec 6223 6063 6224
spec 10926 10904 10927
subst 10910 10912 10893 10923 10928
* 5 3023
* 364 3023
+ 10930 10931
* 17 10820
* 512 10820
+ 10933 10934
= 10935 1
+ 10903 10931
+ 10906 10934
= 10938 10924
= 10934 1
+ 5586 10856
+ 5907 10862
= 10942 1
+ 5252 10856
+ 5271 10862
= 10945 5298
spec 5914 112 5915
refl 10944
law 10948
subst 10946 10856 6203 10947 10949
+ 1 10862
= 10942 10951
refl 10941
law 10953
subst 10952 5586 5252 5916 10954
subst 10943 10944 10904 10950 10955
* 512 8
+ 5907 5913
= 10957 10958
* 519 8
* 519 5
+ 10961 8668
= 10960 10962
all 10963
spec 74 364 883
spec 10964 1 10965
spec 10959 112 10966
subst 10940 10941 10904 10956 10967
refl 10937
law 10969
subst 10939 10931 10904 10968 10970
+ 1 10934
= 10935 10972
= 10933 1
+ 59 6063
+ 69 6088
= 10976 8344
refl 10975
law 10978
subst 10977 59 64 7527 10979
spec 5438 1 5439
spec 72 112 10981
subst 10974 10975 10903 10980 10982
refl 10932
law 10984
subst 10973 10930 10903 10983 10985
subst 10936 10937 10905 10971 10986
* 10900 1
+ 70 5913
= 10988 10989
* 135 1
+ 238 59
= 10991 10992
all 10993
spec 80 5 883
spec 10994 364 10995
spec 10990 3023 10996
subst 10902 10932 10905 10987 10997
subst 10902 10905 10893 10929 10998
* 10898 113
* 10900 2820
= 11001 10988
refl 11000
law 11003
subst 11002 113 3023 10456 11004
* 1 2820
= 10895 11006
spec 5532 5 5533
refl 10894
law 11009
subst 11007 475 10898 11008 11010
subst 10897 11000 10899 11005 11011
subst 10897 10899 10893 10999 11012
subst 10896 10894 10893 11013 11010
+ 5252 6063
+ 64 11015
+ 6203 11016
+ 5271 6088
+ 6087 11018
+ 10907 11019
= 11020 1
+ 6203 11015
+ 64 11022
+ 10907 11018
+ 6087 11024
= 11025 6106
= 11024 1
+ 6203 6063
+ 5252 11028
+ 10907 6088
+ 5271 11030
= 11031 5298
+ 10907 1
+ 1 10907
= 11033 11034
spec 15 6203 883
spec 11035 6063 11036
refl 11029
law 11038
subst 11032 11028 10891 11037 11039
+ 10907 5298
+ 5271 11033
= 11041 11042
* 364 519
+ 11044 8
+ 11044 1
+ 5 11046
= 11045 11047
all 11048
spec 34 6203 883
spec 11049 5252 11050
spec 11043 6063 11051
subst 11027 11029 10892 11040 11052
refl 11023
law 11054
subst 11026 11022 10892 11053 11055
+ 10907 6106
+ 6087 11033
= 11057 11058
spec 11049 64 11050
spec 11059 11015 11060
subst 11021 11023 10893 11056 11061
* 475 1
+ 6063 11063
+ 6203 11064
+ 10907 10881
= 11066 11033
= 10881 1
+ 64 5252
+ 6063 11069
+ 6087 5271
+ 6088 11071
= 11072 1
+ 6063 5252
+ 64 11074
+ 6088 5271
+ 6087 11076
= 11077 6106
spec 8345 5252 8346
refl 11075
law 11080
subst 11078 11074 11015 11079 11081
+ 6088 6106
= 11083 10925
spec 8524 64 8525
spec 11084 5252 11085
subst 11073 11075 11016 11082 11086
= 10881 7467
= 10880 1
* 10898 1
* 10900 5
= 11091 1
+ 59 5586
+ 69 5907
= 11094 1
+ 64 5586
+ 6087 5907
= 11097 6106
refl 11096
law 11099
subst 11098 5586 5252 5916 11100
= 11094 5920
refl 11093
law 11103
subst 11102 59 64 7527 11104
subst 11095 11096 11069 11101 11105
spec 10990 1 10996
subst 11092 11093 11069 11106 11107
= 10880 64
refl 11063
law 11110
subst 11109 475 10898 11008 11111
subst 11089 11090 11069 11108 11112
refl 11064
law 11114
subst 11088 11063 11069 11113 11115
subst 11068 11070 11016 11087 11116
refl 11065
law 11118
subst 11067 11064 11016 11117 11119
+ 1 10881
= 10882 11121
+ 10856 11064
refl 11123
law 11124
subst 11122 10856 6203 10947 11125
subst 10890 11065 11017 11120 11126
subst 10890 11017 10893 11062 11127
subst 10890 10893 10894 11014 11128
subst 10884 113 17 10889 11129
subst 10874 475 127 10879 11130
mp 10870 10871 11131
intro 11132
mp 10867 883 11133
intro 11134
gen 11135
mp 116 883 11136
intro 11137
dne 11138
mp 10861 883 11139
intro 11140
gen 11141
mp 131 883 11142
intro 11143
dne 11144
intro 11145
intro 11146
gen 11147
gen 11148
gen 11149
gen 11150
mp 158 10855 11151
intro 11152
+ 364 112
+ 11154 1
= 11155 133
imp 11156 89
all 11157
imp 11158 89
+ 512 127
+ 11160 1
= 11161 11154
imp 11162 89
all 11163
imp 11164 89
+ 11154 8
= 11166 133
spec 11163 8 883
+ 11160 18
= 11169 3023
+ 5209 1
= 11169 11171
= 11169 1
+ 112 364
+ 5 11174
+ 1 11175
+ 475 113
+ 5209 2820
= 1 11178
= 11178 1
+ 10898 3023
+ 10900 10820
= 11182 1
+ 1 11174
+ 5 11184
spec 32 11174 5696
+ 364 3023
+ 5 11187
+ 512 10820
+ 17 11189
= 11190 25
= 11189 1
+ 1 11154
+ 5 11160
= 11194 8
spec 5532 112 5533
refl 11193
law 11197
subst 11195 11154 11174 11196 11198
+ 512 8
+ 5 2727
= 11200 11201
+ 519 8
+ 5 2742
= 11203 11204
all 11205
spec 34 364 883
spec 11206 1 11207
spec 11202 112 11208
subst 11192 11193 11184 11199 11209
refl 11188
law 11211
subst 11191 11187 11184 11210 11212
+ 10900 1
+ 17 2727
= 11214 11215
spec 5328 364 5329
spec 11216 3023 11217
subst 11183 11188 11185 11213 11218
subst 11183 11185 11176 11186 11219
+ 10898 113
+ 10900 2820
= 11222 11214
refl 11221
law 11224
subst 11223 113 3023 10456 11225
+ 1 2820
= 11178 11227
refl 11177
law 11229
subst 11228 475 10898 11008 11230
subst 11180 11221 11181 11226 11231
subst 11180 11181 11176 11220 11232
subst 11179 11177 11176 11233 11230
+ 11174 13
+ 127 512
+ 11236 799
= 11237 1
+ 1 10898
+ 112 11239
+ 5 10900
+ 127 11241
= 11242 1
+ 112 10898
+ 1 11244
+ 127 10900
+ 5 11246
= 11247 8
+ 127 25
= 11249 10806
spec 5839 5 5840
spec 11250 364 11251
refl 11245
law 11253
subst 11248 11244 11175 11252 11254
spec 5849 10898 5850
subst 11243 11245 11176 11255 11256
+ 364 13
+ 112 11258
+ 512 799
+ 127 11260
= 11261 128
= 11260 1
+ 1 475
+ 5 5209
= 11265 8
refl 11264
law 11267
subst 11266 475 10898 11008 11268
spec 11202 5 11208
subst 11263 11264 11239 11269 11270
refl 11259
law 11272
subst 11262 11258 11239 11271 11273
+ 11236 1
+ 127 2727
= 11275 11276
+ 475 1
= 11278 5836
all 11279
spec 23 112 883
spec 11280 364 11281
spec 11277 13 11282
subst 11238 11259 11240 11274 11283
subst 11238 11240 11176 11257 11284
+ 11174 8
+ 11236 18
= 11287 11275
refl 11286
law 11289
subst 11288 8 13 5638 11290
+ 1 18
= 11169 11292
refl 11166
law 11294
subst 11293 11154 11174 11196 11295
subst 11173 11286 11235 11291 11296
subst 11173 11235 11176 11285 11297
subst 11173 11176 11177 11234 11298
subst 11172 113 17 10889 11299
subst 11170 475 127 10879 11300
mp 11167 11168 11301
intro 11302
mp 11165 883 11303
intro 11304
gen 11305
mp 116 883 11306
intro 11307
dne 11308
mp 11159 883 11309
intro 11310
gen 11311
mp 131 883 11312
intro 11313
dne 11314
intro 11315
intro 11316
gen 11317
gen 11318
gen 11319
gen 11320
mp 145 11153 11321
intro 11322
= 5847 17
spec 10212 8 883
+ 364 18
= 11326 1
= 11326 13
= 1 2661
subst 11329 2820 112 883 2827
refl 112
law 11331
subst 7267 112 2820 11330 11332
+ 1 10820
+ 2661 5
= 1 11335
= 11335 1
+ 3020 5
= 11338 1
+ 5 4163
spec 32 127 5696
+ 17 475
= 11342 25
spec 5603 1 5604
refl 5848
law 11345
subst 11343 128 4163 11344 11346
+ 3020 1
+ 17 2715
= 11348 11349
spec 5328 127 5329
spec 11350 1 11351
subst 11339 5848 11340 11347 11352
subst 11339 11340 11334 11341 11353
= 11335 13
spec 5603 5 5604
refl 6155
law 11357
subst 11355 2820 10820 11356 11358
subst 11337 10829 11334 11354 11359
subst 11336 6155 11334 11360 11358
+ 127 13
+ 364 799
= 11363 1
+ 5 2661
= 11365 8
refl 11227
law 11367
subst 11366 2820 10820 11356 11368
all 11202
spec 34 127 883
spec 11370 1 11371
spec 5838 5 11372
subst 11364 11227 11334 11369 11373
= 11326 2715
refl 5847
law 11376
subst 11375 8 13 5638 11377
subst 11327 11362 11334 11374 11378
subst 11327 11334 6155 11361 11379
subst 11328 2820 112 11333 11380
subst 11327 113 17 10889 11381
mp 11324 11325 11382
intro 11383
mp 10214 883 11384
intro 11385
gen 11386
mp 116 883 11387
intro 11388
dne 11389
mp 4877 883 11390
intro 11391
gen 11392
mp 116 883 11393
intro 11394
dne 11395
intro 11396
intro 11397
gen 11398
gen 11399
gen 11400
mp 126 11323 11401
intro 11402
= 8052 1
spec 106 0 883
= 8054 1
subst 11406 5 1 883 8058
mp 11404 11405 11407
intro 11408
intro 11409
gen 11410
gen 11411
mp 111 11403 11412
intro 11413
= 8079 193
spec 100 51 883
= 1 6
subst 11417 193 216 8098 10616
subst 8083 216 193 11418 8081
mp 11415 11416 11419
intro 11420
gen 11421
mp 103 11414 11422
intro 11423
spec 95 1 883
spec 3 1 883
mp 3 11425 11426
intro 11427
gen 11428
mp 98 11424 11429
intro 11430
= 8084 1
spec 90 0 883
mp 11432 11433 8088
intro 11434
gen 11435
mp 93 11431 11436
intro 11437
* 69 193
* 5 193
* 17 11440
= 11439 11441
imp 84 11442
all 11443
* 59 0
* 1 0
* 5 11446
= 11445 11447
ind 84
* 69 0
= 11450 1
* 5 0
* 17 0
= 11453 70
= 1 11452
mul0 1
law 11456
refl 11446
law 11458
subst 11455 11446 0 11457 11459
refl 11452
law 11461
subst 11454 0 11446 11460 11462
= 1 11453
mul0 5
law 11465
subst 11464 11452 0 11466 11462
subst 9615 11452 11447 11463 11467
mul0 59
law 11469
subst 11451 0 11447 11468 11470
mp 11448 11449 11471
* 348 6
= 11473 1
+ 82 69
* 348 5
+ 11476 348
= 11477 1
+ 83 69
+ 8774 348
= 11480 1
+ 59 5
* 17 11482
+ 69 17
* 112 11484
= 11485 238
* 17 6
= 1 11487
mulS 5 1
law 11489
refl 11440
law 11491
subst 11488 11440 11482 11490 11492
refl 11483
law 11494
subst 11486 11482 11440 11493 11495
= 1 11485
+ 69 1
* 112 11498
+ 8774 238
= 11499 11500
spec 6291 59 6292
spec 11501 5 11502
subst 11497 11483 11479 11503 11495
subst 11481 11483 11441 11496 11504
= 11477 7832
refl 11475
law 11507
subst 11506 82 83 883 11508
subst 11478 11479 11441 11505 11509
mulS 69 1
law 11511
subst 11474 11475 11441 11510 11512
intro 11513
gen 11514
mp 11444 11472 11515
gen 11516
gen 11517
mp 87 11438 11518
intro 11519
+ 112 17
* 11521 5
= 11522 1
* 1 18
* 5 11521
= 11525 1
+ 7435 64
+ 6063 6087
= 11528 1
+ 70 64
+ 148 6087
+ 148 1
= 11531 11532
spec 66 1 883
spec 65 5 11534
refl 11530
law 11536
subst 11533 64 59 11535 11537
+ 1 6087
= 11528 11539
spec 65 17 11534
refl 11527
law 11542
subst 11540 7435 70 11541 11543
subst 11529 11530 77 11538 11544
* 5 113
+ 6063 59
= 11546 11547
spec 73 17 5475
spec 11548 5 11549
subst 11526 11527 77 11545 11550
* 11521 1
* 1 11521
= 11552 11553
spec 66 18 883
spec 11554 1 11555
subst 11523 11524 77 11551 11556
gen 11557
gen 11558
gen 11559
mp 81 11520 11560
intro 11561
* 17 10640
* 17 193
+ 69 11564
= 11563 11565
imp 72 11566
all 11567
* 5 8084
+ 59 11452
= 11569 11570
ind 72
* 17 8052
= 11573 1
= 69 1
+ 59 0
+ 69 0
= 11577 11498
refl 11576
law 11579
subst 11578 0 11452 11467 11580
= 1 11577
add0 59
law 11583
subst 11582 11576 59 11584 11580
subst 11575 11576 11570 11581 11585
= 11573 70
refl 11569
law 11588
subst 11587 8084 1 8088 11589
subst 11574 59 11570 11586 11590
mp 11571 11572 11591
* 112 10654
= 11593 1
* 17 9
s 18
* 112 11596
= 11597 1
+ 68 17
* 112 18
+ 11600 112
= 11601 1
+ 71 17
+ 348 148
+ 11604 112
= 11605 1
+ 70 17
+ 69 11607
+ 148 112
+ 348 11609
+ 348 1
= 11610 11611
* 112 6
= 1 11613
mulS 17 1
law 11615
refl 11564
law 11617
subst 11614 11564 11607 11616 11618
refl 11608
law 11620
subst 11612 11607 11564 11619 11621
+ 11604 1
+ 348 11532
= 11623 11624
+ 6058 5
+ 11626 1
+ 6058 8
= 11627 11628
all 11629
spec 23 69 883
spec 11630 70 11631
spec 11625 17 11632
subst 11606 11608 11565 11622 11633
= 11601 3023
refl 11599
law 11636
subst 11635 68 71 883 11637
subst 11602 11603 11565 11634 11638
mulS 17 8
law 11640
subst 11598 11599 11565 11639 11641
= 11593 238
addS 5 1
law 11644
refl 11563
law 11646
subst 11643 10640 9 11645 11647
subst 11594 11595 11565 11642 11648
intro 11649
gen 11650
mp 11568 11592 11651
gen 11652
gen 11653
mp 75 11562 11654
intro 11655
= 11440 9641
imp 65 11657
all 11658
= 11446 48
ind 65
= 11452 1
* 0 5
= 1 11663
spec 49 1 883
refl 48
law 11666
subst 11664 48 0 11665 11667
subst 11662 0 48 11668 11457
mp 11660 11661 11669
= 11487 1
= 11484 1
+ 64 5
* 6 17
= 1 11674
spec 62 1 883
spec 61 5 11676
refl 9641
law 11678
subst 11675 9641 11673 11677 11679
= 11484 42
refl 11482
law 11682
subst 11681 59 64 883 11683
subst 11672 11673 9641 11680 11684
subst 11671 11482 9641 11685 11490
intro 11686
gen 11687
mp 11659 11670 11688
gen 11689
mp 67 11656 11690
intro 11691
* 6 193
+ 11440 193
= 11693 11694
imp 61 11695
all 11696
+ 11446 0
= 9765 11698
ind 61
= 9769 1
+ 11452 0
= 1 11702
add0 11446
law 11704
refl 11698
law 11706
subst 11703 11698 11446 11705 11707
subst 9615 11446 11698 11708 11460
subst 11701 0 11698 11709 9773
mp 11699 11700 11710
* 168 6
= 11712 1
+ 8309 168
= 11714 1
+ 60 6
+ 69 5
+ 11717 168
= 11718 1
+ 60 5
s 11720
+ 11717 17
s 11722
= 11723 1
+ 11482 1
s 11725
+ 11484 5
s 11727
= 11728 1
+ 11482 193
+ 11484 6
= 11731 10642
refl 11730
law 11733
subst 11732 11482 11440 11493 11734
= 1 11731
addS 11482 1
law 11737
subst 11736 11730 11726 11738 11734
subst 11729 11730 11694 11735 11739
= 11723 193
+ 11717 1
+ 11498 5
= 11742 11743
+ 445 1
+ 11611 5
= 11745 11746
all 11747
spec 29 59 883
spec 11748 1 11749
spec 11744 5 11750
refl 11721
law 11752
subst 11741 11720 11725 11751 11753
subst 11724 11726 11694 11740 11754
addS 60 5
law 11756
subst 11719 11721 11694 11755 11757
= 11714 10646
subst 11759 58 60 883 9895
subst 11715 11716 11694 11758 11760
mulS 6 1
law 11762
subst 11713 9893 11694 11761 11763
intro 11764
gen 11765
mp 11697 11711 11766
gen 11767
mp 63 11692 11768
intro 11769
* 51 193
= 11771 193
imp 56 11772
all 11773
* 51 0
= 11775 0
ind 56
mul0 51
law 11778
mp 11776 11777 11779
* 51 6
= 11781 1
+ 55 51
+ 719 51
= 11784 1
+ 55 0
s 11786
+ 719 0
s 11788
= 11789 1
s 55
= 720 193
refl 11791
law 11793
subst 11792 55 1 883 11794
= 11789 193
add0 55
law 11797
refl 11787
law 11799
subst 11796 11786 55 11798 11800
subst 11790 11791 193 11795 11801
addS 55 0
law 11803
subst 11785 11787 193 11802 11804
mulS 51 1
law 11806
subst 11782 11783 193 11805 11807
intro 11808
gen 11809
mp 11774 11780 11810
mp 57 11770 11811
intro 11812
= 5421 1
+ 11446 1
+ 11452 5
= 11816 1
= 11816 13
refl 11815
law 11819
subst 11818 11446 0 11457 11820
subst 11817 2 1 11426 11821
mulS 1 0
law 11823
subst 11814 11815 1 11822 11824
gen 11825
mp 54 11813 11826
intro 11827
* 0 193
= 11829 0
imp 49 11830
all 11831
* 0 0
= 11833 0
ind 49
mul0 0
law 11836
mp 11834 11835 11837
* 0 6
= 11839 1
+ 48 0
+ 11663 0
= 11842 1
add0 48
law 11844
subst 11843 48 0 883 11845
mulS 0 1
law 11847
subst 11840 11841 0 11846 11848
intro 11849
gen 11850
mp 11832 11838 11851
mp 50 11828 11852
intro 11853
= 113 25
imp 11855 4160
= 128 8
= 127 5
imp 11857 11858
all 11859
spec 40 17 883
spec 11860 5 11861
spec 11856 1 11862
= 135 1
= 10702 1
spec 14 5 8080
subst 11865 13 8 11866 883
subst 11864 42 8 11867 10738
mp 36 11863 11868
intro 11869
gen 11870
gen 11871
gen 11872
mp 47 11854 11873
intro 11874
+ 17 193
= 11876 10640
imp 11877 37
imp 38 11878
all 11879
= 8052 8084
imp 11881 104
ind 38
subst 11406 8084 1 8088 883
subst 3688 8052 1 11884 10659
intro 11885
mp 11882 11883 11886
= 10697 9
inj 25 8
law 11889
+ 112 6
= 11891 1
subst 11892 10640 9 11645 883
= 1 11891
addS 17 1
law 11895
refl 11876
law 11897
subst 11894 11876 10697 11896 11898
subst 10700 11876 9 11893 11899
mp 11888 11890 11900
mp 36 883 11901
intro 11902
intro 11903
gen 11904
mp 11880 11887 11905
gen 11906
gen 11907
mp 41 11875 11908
intro 11909
+ 112 18
= 11911 1
+ 11521 5
= 11913 1
+ 799 1
+ 17 112
+ 11916 1
= 11917 6133
spec 5328 17 5329
spec 11918 1 11919
= 11913 13
spec 3024 5 3025
refl 19
law 11923
subst 11921 18 799 11922 11924
subst 11914 11915 31 11920 11925
= 1 11913
+ 11521 1
= 11928 6132
spec 6157 5 6158
spec 11929 1 11930
subst 11927 19 20 11931 11924
subst 11912 19 31 11926 11932
gen 11933
gen 11934
gen 11935
mp 35 11910 11936
intro 11937
+ 17 13
+ 135 17
= 1 11940
spec 6157 1 6158
spec 5327 5 11942
refl 26
law 11944
subst 11941 26 11939 11943 11945
= 11911 113
refl 20
law 11948
subst 11947 8 13 5638 11949
subst 11912 11939 26 11946 11950
subst 11914 20 26 11951 11931
gen 11952
gen 11953
gen 11954
mp 30 11938 11955
intro 11956
+ 18 193
+ 17 10640
= 11958 11959
imp 21 11960
all 11961
+ 8 0
+ 5 8084
= 11963 11964
ind 21
+ 18 0
= 11967 1
= 18 25
= 1 8052
refl 8084
law 11971
subst 11970 8084 1 8088 11972
refl 8
law 11974
subst 11969 1 8084 11973 11975
add0 8
law 11977
subst 11968 8 11964 11976 11978
mp 11965 11966 11979
+ 11521 6
= 11981 1
s 19
s 11913
= 11984 1
s 20
s 11911
= 11987 1
+ 17 9
+ 112 11596
= 11990 113
= 1 10654
subst 11992 10640 9 11645 10670
refl 11989
law 11994
subst 11991 9 10640 11993 11995
= 1 11990
addS 17 8
law 11998
subst 11997 11989 11986 11999 11995
subst 11988 11989 11959 11996 12000
= 11984 193
refl 11983
law 12003
subst 12002 19 20 883 12004
subst 11985 11986 11959 12001 12005
addS 18 1
law 12007
subst 11982 11983 11959 12006 12008
intro 12009
gen 12010
mp 11962 11980 12011
gen 12012
gen 12013
mp 24 11957 12014
intro 12015
= 10640 8022
imp 14 12017
all 12018
= 8084 2
ind 14
+ 0 5
= 1 12022
refl 2
law 12024
subst 12023 2 1 11426 12025
subst 11404 1 2 12026 8088
mp 12020 12021 12027
= 11596 1
s 13
= 1 8025
spec 11 1 883
spec 10 5 12032
subst 12031 8022 12030 12033 8100
= 11596 193
refl 9
law 12036
subst 12035 8 13 883 12037
subst 12029 12030 8022 12034 12038
subst 10655 9 8022 12039 11645
intro 12040
gen 12041
mp 12019 12028 12042
gen 12043
mp 16 12016 12044
intro 12045
+ 6 193
s 10640
= 12047 12048
imp 10 12049
all 12050
+ 193 0
= 12052 8085
ind 10
+ 6 0
= 12055 1
subst 10591 1 8084 11973 10616
add0 193
law 12058
subst 12056 193 8085 12057 12059
mp 12053 12054 12060
+ 168 6
= 12062 1
s 7
s 8028
= 12065 1
s 9
s 11596
= 12068 193
refl 12067
law 12070
subst 12069 9 10640 11993 12071
= 12065 193
refl 12064
law 12074
subst 12073 7 9 883 12075
subst 12066 12067 12048 12072 12076
addS 6 1
law 12078
subst 12063 12064 12048 12077 12079
intro 12080
gen 12081
mp 12051 12061 12082
gen 12083
mp 12 12046 12084
intro 12085
+ 0 193
= 12087 193
imp 3 12088
all 12089
+ 0 0
= 12091 0
ind 3
add0 0
law 12094
mp 12092 12093 12095
+ 0 6
= 12097 1
s 2
s 12022
= 12100 193
refl 12099
law 12102
subst 12101 2 1 883 12103
addS 0 1
law 12105
subst 12098 12099 193 12104 12106
intro 12107
gen 12108
mp 12090 12096 12109
mp 4 12086 12110"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)) → False)) → False) → False)) → False) → (((((n15 + n14) = n16) → False) → ((n16 + n14) = n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n2) * n1))) + n11)) → False)) → False) → False)) → False) → (((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + (n3 * n4))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n2)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)) → False)) → False) → False)) → False) → (((((n15 + n14) = n16) → False) → ((n16 + n14) = n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n7)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)))) ∧ ((((n15 + n14) = n16) → False) → ((n16 + n14) = n15)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n2) * n1))) + n11)))) ∧ ((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + (n3 * n4))))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n2))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n7)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)))) ∧ ((((n15 + n14) = n16) → False) → ((n16 + n14) = n15)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9)))))))))))))))))))))) :=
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
