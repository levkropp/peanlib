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
= 25 7
imp 26 9
all 27
imp 28 9
+ 14 23
= 13 30
imp 31 9
all 32
imp 33 9
imp 34 9
imp 29 35
imp 36 9
s 5
+ 38 3
= 39 0
imp 40 9
all 41
imp 42 9
s 13
+ 44 3
v n4
* 24 46
s 47
= 45 48
imp 49 9
all 50
imp 51 9
v n5
* 3 48
+ 54 13
= 53 55
imp 56 9
all 57
imp 58 9
imp 59 9
imp 52 60
imp 61 9
s 53
* 63 5
s 64
= 25 65
imp 66 9
all 67
imp 68 9
* 3 65
+ 70 23
= 13 71
imp 72 9
all 73
imp 74 9
imp 75 9
imp 69 76
imp 77 9
v n6
= 39 79
imp 80 9
all 81
imp 82 9
v n14
* 63 84
s 85
= 45 86
imp 87 9
all 88
imp 89 9
v n15
* 3 86
+ 92 13
= 91 93
imp 94 9
all 95
imp 96 9
imp 97 9
imp 90 98
imp 99 9
v n10
s 101
* 102 84
s 103
= 39 104
imp 105 9
all 106
imp 107 9
* 3 104
+ 109 5
= 91 110
imp 111 9
all 112
imp 113 9
imp 114 9
imp 108 115
imp 116 9
+ 5 13
= 118 3
imp 119 9
+ 3 13
= 121 5
imp 120 122
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 100 127
imp 128 9
imp 129 9
all 130
imp 131 9
imp 132 9
all 133
imp 134 9
* 13 5
s 136
+ 137 3
s 24
* 139 46
s 140
= 138 141
imp 142 9
all 143
imp 144 9
* 3 141
+ 146 136
= 53 147
imp 148 9
all 149
imp 150 9
imp 151 9
imp 145 152
imp 153 9
imp 154 9
imp 135 155
imp 156 9
imp 157 9
imp 62 158
imp 159 9
imp 160 9
all 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 83 166
all 167
imp 168 9
imp 78 169
imp 170 9
imp 171 9
imp 22 172
imp 173 9
imp 174 9
all 175
imp 176 9
imp 177 9
all 178
imp 179 9
imp 180 155
imp 181 9
imp 182 9
imp 62 183
imp 184 9
imp 185 9
all 186
imp 187 9
imp 188 9
all 189
imp 190 9
imp 43 191
all 192
imp 193 9
imp 37 194
imp 195 9
imp 196 9
imp 22 197
imp 198 9
imp 199 9
all 200
imp 201 9
imp 202 9
all 203
imp 204 9
= 3 1
imp 205 206
all 207
all 208
all 209"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
s 51
+ 324 1
* 51 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 51
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
+ 229 1
= 341 327
imp 342 89
all 343
imp 344 89
+ 332 107
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
= 7 0
imp 354 89
all 355
imp 356 89
* 209 5
s 358
= 341 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 107
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
v n6
= 7 373
imp 374 89
all 375
imp 376 89
v n14
* 209 378
s 379
= 155 380
imp 381 89
all 382
imp 383 89
v n15
* 1 380
+ 386 17
= 385 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 384 392
imp 393 89
v n10
s 395
* 396 378
s 397
= 7 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 5
= 385 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
+ 5 17
= 412 1
imp 413 89
= 42 5
imp 414 415
imp 416 89
imp 411 417
imp 418 89
imp 419 89
imp 394 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
s 69
+ 429 1
s 229
* 431 122
s 432
= 430 433
imp 434 89
all 435
imp 436 89
* 1 433
+ 438 69
= 208 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 437 444
imp 445 89
imp 446 89
imp 428 447
imp 448 89
imp 449 89
imp 304 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 377 458
all 459
imp 460 89
imp 372 461
imp 462 89
imp 463 89
imp 340 464
imp 465 89
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 447
imp 473 89
imp 474 89
imp 304 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 357 483
all 484
imp 485 89
imp 353 486
imp 487 89
imp 488 89
imp 340 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 494 89
all 495
hyp
= 5 51
= 17 51
* 51 17
s 500
= 207 501
imp 502 89
all 503
imp 504 89
* 1 501
+ 506 122
= 107 507
imp 508 89
all 509
imp 510 89
imp 511 89
imp 505 512
imp 513 89
= 7 501
imp 515 89
all 516
imp 517 89
+ 506 5
= 107 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
= 107 1
imp 526 527
imp 514 528
* 51 107
s 530
= 155 531
imp 532 89
all 533
imp 534 89
* 1 531
+ 536 17
= 122 537
imp 538 89
all 539
imp 540 89
imp 541 89
imp 535 542
imp 543 89
= 7 531
imp 545 89
all 546
imp 547 89
+ 536 5
= 122 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 548 554
imp 555 89
imp 556 99
imp 544 557
all 558
= 373 297
imp 560 89
all 561
imp 562 89
imp 563 89
imp 295 564
imp 565 89
= 373 309
imp 567 89
all 568
imp 569 89
imp 570 89
imp 308 571
imp 572 89
imp 573 99
imp 566 574
all 575
all 576
all 577
spec 322 5 497
spec 578 1 579
spec 320 0 580
spec 559 17 581
spec 529 51 582
mp 353 583 497
mp 340 584 497
intro 585
mp 485 497 497
intro 587
intro 588
mp 487 497 589
intro 590
dne 591
mp 485 586 592
intro 593
mp 353 497 497
intro 595
intro 596
mp 487 497 597
intro 598
dne 599
mp 353 594 600
intro 601
mp 488 497 497
intro 603
intro 604
mp 490 497 605
intro 606
dne 607
mp 488 602 608
intro 609
mp 340 497 497
intro 611
intro 612
mp 490 497 613
intro 614
dne 615
mp 340 610 616
intro 617
mp 491 618 497
mp 499 497 619
intro 620
gen 621
mp 493 497 622
intro 623
dne 624
mp 498 497 625
intro 626
gen 627
mp 496 497 628
intro 629
dne 630
intro 631
gen 632
gen 633
gen 634
intro 635
* 291 1
+ 637 5
= 638 208
imp 639 89
all 640
imp 641 89
imp 642 89
imp 308 643
imp 644 89
+ 637 17
= 646 208
imp 647 89
all 648
imp 649 89
imp 650 89
imp 295 651
imp 652 89
* 206 208
s 654
= 341 655
imp 656 89
all 657
imp 658 89
* 655 1
+ 660 107
= 661 373
imp 662 89
all 663
imp 664 89
imp 665 89
imp 659 666
imp 667 89
= 7 655
imp 669 89
all 670
imp 671 89
+ 660 5
= 673 373
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 17 1
imp 680 681
imp 668 682
* 209 373
s 684
= 155 685
imp 686 89
all 687
imp 688 89
* 685 1
+ 690 17
v n7
= 691 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
= 7 685
imp 700 89
all 701
imp 702 89
+ 690 5
= 704 692
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 99
imp 699 712
all 713
v n8
= 235 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 233 720
imp 721 89
= 247 715
imp 723 89
all 724
imp 725 89
imp 726 89
imp 246 727
imp 728 89
imp 729 99
imp 722 730
all 731
all 732
spec 259 122 497
spec 733 261 734
spec 714 5 735
spec 683 1 736
* 1 655
+ 738 5
= 373 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 672 744
imp 745 89
imp 746 680
* 154 373
s 748
= 7 749
imp 750 89
all 751
imp 752 89
* 1 749
+ 754 5
= 692 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 753 760
imp 761 89
* 749 1
+ 763 5
= 764 692
imp 765 89
all 766
imp 767 89
imp 768 89
imp 753 769
imp 770 89
imp 762 771
all 772
= 715 268
imp 774 89
all 775
imp 776 89
imp 777 89
imp 266 778
imp 779 89
= 277 715
imp 781 89
all 782
imp 783 89
imp 784 89
imp 266 785
imp 786 89
imp 780 787
all 788
all 789
spec 288 122 497
spec 790 107 791
spec 773 17 792
spec 747 5 793
mp 304 794 497
mp 653 737 795
spec 747 1 793
mp 316 797 497
mp 645 796 798
intro 799
intro 800
gen 801
gen 802
gen 803
gen 804
gen 805
mp 323 636 806
intro 807
mp 266 497 497
intro 809
intro 810
mp 274 497 811
intro 812
dne 813
mp 266 497 814
mp 272 497 497
intro 816
intro 817
mp 274 497 818
intro 819
dne 820
spec 648 1 497
* 291 5
+ 823 17
= 824 1
= 1 208
refl 122
law 827
subst 826 122 268 497 828
= 824 42
= 637 296
spec 66 262 497
spec 831 1 832
refl 277
law 834
subst 830 276 267 833 835
subst 825 268 122 829 836
mp 278 822 837
intro 838
mp 650 497 839
intro 840
gen 841
mp 271 821 842
intro 843
dne 844
mp 281 815 845
intro 846
intro 847
gen 848
gen 849
gen 850
gen 851
mp 289 808 852
intro 853
imp 219 89
all 855
= 107 17
+ 214 17
= 215 858
+ 1 122
+ 1 107
= 860 861
= 122 107
imp 862 863
+ 1 208
= 865 13
= 208 5
imp 866 867
all 868
spec 46 107 497
spec 869 17 870
spec 864 214 871
* 209 17
+ 873 122
= 874 1
= 373 1
* 209 1
+ 877 107
+ 873 107
= 878 879
= 1 5
= 1 17
= 8 107
imp 883 89
all 884
imp 885 89
imp 886 681
imp 116 887
spec 197 5 497
spec 888 1 889
= 341 209
imp 891 89
all 892
imp 893 89
s 373
= 207 895
imp 896 89
all 897
imp 898 89
+ 358 107
= 900 373
+ 877 122
= 902 373
imp 903 182
imp 901 904
imp 899 905
+ 209 1
s 692
= 907 908
imp 909 89
all 910
imp 911 89
* 895 5
+ 913 122
= 914 692
* 895 1
+ 916 208
= 917 692
imp 918 182
imp 915 919
imp 912 920
all 921
+ 895 1
s 715
= 923 924
imp 925 89
all 926
imp 927 89
* 908 5
+ 929 208
= 930 715
* 908 1
+ 932 17
= 933 715
imp 934 182
imp 931 935
imp 928 936
all 937
all 938
v n9
s 940
= 207 941
imp 942 89
all 943
imp 944 89
* 924 5
+ 946 107
= 947 940
* 924 1
+ 949 17
= 950 940
imp 951 182
imp 948 952
imp 945 953
all 954
all 955
all 956
= 215 395
= 218 395
imp 959 182
imp 958 960
imp 213 961
all 962
all 963
all 964
all 965
spec 227 208 497
spec 966 122 967
spec 957 17 968
spec 939 107 969
spec 922 1 970
spec 906 5 971
mp 894 972 497
mp 219 973 497
mp 216 974 497
mp 103 890 975
= 907 895
imp 977 89
all 978
imp 979 89
= 874 373
= 878 373
imp 982 886
imp 981 983
imp 980 984
= 923 908
imp 986 89
all 987
imp 988 89
+ 913 208
= 990 692
+ 916 122
= 992 692
imp 993 182
imp 991 994
imp 989 995
all 996
+ 908 1
= 998 924
imp 999 89
all 1000
imp 1001 89
+ 929 373
= 1003 715
imp 1004 935
imp 1002 1005
all 1006
all 1007
spec 957 107 968
spec 1008 17 1009
spec 997 5 1010
spec 985 1 1011
mp 213 1012 497
mp 216 1013 497
mp 219 1014 497
mp 182 976 1015
refl 5
law 1017
subst 882 5 1 1016 1018
refl 1
law 1020
subst 881 1 5 1019 1021
refl 858
law 1023
subst 880 5 1 1022 1024
= 1 900
refl 218
law 1027
subst 1026 218 208 497 1028
subst 876 218 858 1025 1029
subst 875 208 858 1030 497
mp 859 872 1031
mp 857 497 1032
intro 1033
gen 1034
mp 856 497 1035
intro 1036
dne 1037
mp 37 497 1038
intro 1039
gen 1040
mp 238 497 1041
intro 1042
dne 1043
intro 1044
mp 251 497 497
intro 1046
intro 1047
mp 253 497 1048
intro 1049
dne 1050
mp 251 1045 1051
intro 1052
mp 246 497 497
intro 1054
intro 1055
mp 253 497 1056
intro 1057
dne 1058
mp 246 1053 1059
intro 1060
mp 254 1061 497
intro 1062
mp 239 497 497
intro 1064
intro 1065
mp 241 497 1066
intro 1067
dne 1068
mp 239 1063 1069
intro 1070
mp 233 497 497
intro 1072
intro 1073
mp 241 497 1074
intro 1075
dne 1076
mp 233 1071 1077
intro 1078
mp 242 1079 497
intro 1080
intro 1081
gen 1082
gen 1083
gen 1084
gen 1085
mp 260 854 1086
intro 1087
s 874
+ 1089 1
= 1090 874
imp 1091 89
all 1092
imp 1093 89
spec 167 215 497
+ 900 1
= 1096 874
imp 1097 89
all 1098
imp 1099 89
= 1090 900
imp 1101 89
all 1102
imp 1103 89
* 895 107
+ 1105 208
s 1106
+ 1107 1
* 895 17
+ 1109 122
= 1108 1110
imp 1111 89
all 1112
imp 1113 89
+ 1110 1
= 1115 5
imp 1116 89
all 1117
imp 1118 89
= 1108 5
imp 1120 89
all 1121
imp 1122 89
imp 1119 1123
imp 1114 1124
* 908 122
+ 1126 373
s 1127
+ 1128 1
= 1129 17
imp 1130 89
all 1131
imp 1132 89
= 1129 5
imp 1134 89
all 1135
imp 1136 89
imp 103 1137
imp 1133 1138
all 1139
s 215
spec 120 1141 497
spec 1140 218 1142
spec 1125 215 1143
+ 873 209
+ 1145 1
= 1146 900
imp 1147 89
all 1148
imp 1149 89
= 1090 1145
imp 1151 89
all 1152
imp 1153 89
+ 1105 895
= 1108 1155
imp 1156 89
all 1157
imp 1158 89
+ 1155 1
= 1160 5
imp 1161 89
all 1162
imp 1163 89
imp 1164 1123
imp 1159 1165
+ 214 206
spec 1140 1167 1142
spec 1166 218 1168
+ 873 206
+ 1170 1
= 1171 1145
imp 1172 89
all 1173
imp 1174 89
= 1090 1170
imp 1176 89
all 1177
imp 1178 89
+ 1105 209
= 1108 1180
imp 1181 89
all 1182
imp 1183 89
+ 1180 1
= 1185 5
imp 1186 89
all 1187
imp 1188 89
imp 1189 1123
imp 1184 1190
+ 214 229
spec 1140 1192 1142
spec 1191 1167 1193
= 1141 1192
= 1089 1
imp 1196 1123
spec 105 1141 497
spec 1197 1192 1198
= 1 1170
addS 214 107
law 1201
refl 1192
law 1203
subst 1200 1192 1141 1202 1204
mp 1195 1199 1205
mp 1179 1194 1206
+ 873 1
= 1208 873
imp 1209 89
all 1210
imp 1211 89
+ 1105 1
= 1213 1105
imp 1214 89
all 1215
imp 1216 89
= 907 5
imp 1218 89
all 1219
imp 1220 89
+ 1105 5
= 1185 1222
imp 1223 89
all 1224
imp 1225 89
imp 1221 1226
imp 1217 1227
+ 1126 1
= 1229 1126
imp 1230 89
all 1231
imp 1232 89
+ 1126 17
+ 1234 1
+ 1126 5
= 1235 1236
imp 1237 89
all 1238
imp 1239 89
imp 103 1240
imp 1233 1241
all 1242
* 924 208
+ 1244 1
= 1245 107
imp 1246 89
all 1247
imp 1248 89
+ 1244 17
+ 1250 1
= 1251 130
imp 1252 89
all 1253
imp 1254 89
imp 103 1255
imp 1249 1256
all 1257
all 1258
spec 139 214 497
spec 1259 214 1260
spec 1243 229 1261
spec 1228 206 1262
spec 92 214 497
mp 1212 1263 1264
mp 213 1265 497
mp 1175 1207 1266
mp 1154 1169 1267
+ 358 1
= 1269 900
imp 1270 89
all 1271
imp 1272 89
= 1146 358
imp 1274 89
all 1275
imp 1276 89
= 1160 1109
imp 1278 89
all 1279
imp 1280 89
+ 1109 1
= 1282 5
imp 1283 89
all 1284
imp 1285 89
imp 1286 1164
imp 1281 1287
+ 1126 908
+ 1289 1
= 1290 17
imp 1291 89
all 1292
imp 1293 89
= 1290 5
imp 1295 89
all 1296
imp 1297 89
imp 103 1298
imp 1294 1299
all 1300
spec 120 1167 497
spec 1301 217 1302
spec 1288 218 1303
* 209 154
+ 1305 1
= 1306 358
imp 1307 89
all 1308
imp 1309 89
= 1146 1305
imp 1311 89
all 1312
imp 1313 89
* 895 229
= 1160 1315
imp 1316 89
all 1317
imp 1318 89
+ 1315 1
= 1320 5
imp 1321 89
all 1322
imp 1323 89
imp 1324 1164
imp 1319 1325
* 206 6
spec 1301 1327 1302
spec 1326 217 1328
= 1167 1327
= 1145 1
imp 1331 1164
spec 105 1167 497
spec 1332 1327 1333
= 1 1305
mulS 206 5
law 1336
refl 1327
law 1338
subst 1335 1327 1167 1337 1339
mp 1330 1334 1340
mp 1314 1329 1341
= 907 209
imp 1343 89
all 1344
imp 1345 89
= 923 895
imp 1347 89
all 1348
imp 1349 89
= 341 5
imp 1351 89
all 1352
imp 1353 89
= 1320 913
imp 1355 89
all 1356
imp 1357 89
imp 1354 1358
imp 1350 1359
= 998 908
imp 1361 89
all 1362
imp 1363 89
* 908 17
+ 1365 1
= 1366 929
imp 1367 89
all 1368
imp 1369 89
imp 103 1370
imp 1364 1371
all 1372
+ 924 1
= 1374 107
imp 1375 89
all 1376
imp 1377 89
* 924 17
+ 1379 1
= 1380 143
imp 1381 89
all 1382
imp 1383 89
imp 103 1384
imp 1378 1385
all 1386
all 1387
spec 152 206 497
spec 1388 206 1389
spec 1373 6 1390
spec 1360 1 1391
spec 92 206 497
mp 1346 1392 1393
mp 190 1394 497
mp 1310 1342 1395
mp 1277 1304 1396
= 218 218
spec 1271 17 497
mp 1398 1399 1028
intro 1400
mp 1273 1397 1401
mp 1150 1268 1402
mp 1104 1144 1403
= 218 215
= 900 1
imp 1406 1119
spec 105 218 497
spec 1407 215 1408
= 1 874
refl 215
law 1411
subst 1410 215 208 497 1412
subst 1406 208 215 1413 497
mp 1405 1409 1414
mp 1100 1404 1415
mp 1094 1095 1416
intro 1417
imp 182 89
spec 204 1 497
spec 203 5 1420
mp 1419 1421 497
mp 190 1418 1422
intro 1423
dne 1424
intro 1425
intro 1426
intro 1427
gen 1428
gen 1429
gen 1430
gen 1431
gen 1432
gen 1433
mp 228 1088 1434
intro 1435
imp 881 89
spec 193 1 497
spec 192 5 1438
imp 116 89
imp 1440 886
spec 184 5 497
spec 1441 1 1442
mp 178 1443 497
mp 182 1439 1444
imp 681 116
spec 105 5 497
spec 1446 1 1447
subst 881 1 5 497 1021
mp 99 1448 1449
mp 103 497 1450
intro 1451
mp 1437 1445 1452
intro 1453
gen 1454
gen 1455
mp 205 1436 1456
intro 1457
= 155 17
imp 1459 89
all 1460
imp 1461 89
spec 167 5 497
= 341 17
imp 1464 89
all 1465
imp 1466 89
imp 103 1354
imp 1467 1468
= 207 17
imp 1470 89
all 1471
imp 1472 89
= 207 5
imp 1474 89
all 1475
imp 1476 89
imp 103 1477
imp 1473 1478
all 1479
spec 120 6 497
spec 1480 1 1481
spec 1469 5 1482
imp 681 89
imp 1484 1354
imp 116 1485
spec 193 5 497
spec 1486 1 1487
mp 103 1488 497
mp 186 1489 497
mp 190 1483 1490
mp 182 1491 497
mp 1462 1463 1492
intro 1493
dne 1494
intro 1495
intro 1496
gen 1497
gen 1498
mp 198 1458 1499
intro 1500
spec 176 1 497
mp 170 1502 497
= 207 107
imp 1504 89
all 1505
imp 1506 89
spec 1505 1 497
+ 206 5
= 1509 1
= 1 107
= 1 128
refl 130
law 1513
subst 1512 130 17 497 1514
refl 17
law 1516
subst 1511 17 130 1515 1517
= 1509 123
subst 882 5 171 497 1018
+ 51 861
+ 107 171
+ 122 6
= 1 1523
= 1523 1
+ 51 1
+ 107 1526
+ 51 5
+ 122 1528
= 1529 1
+ 51 108
+ 122 5
+ 51 1532
= 1533 1526
= 123 860
spec 15 107 497
spec 1535 1 1536
refl 1531
law 1538
subst 1534 108 861 1537 1539
+ 122 1526
+ 51 123
= 1541 1542
+ 208 8
+ 208 1
+ 5 1545
= 1544 1546
all 1547
spec 34 107 497
spec 1548 51 1549
spec 1543 1 1550
subst 1530 1531 1521 1540 1551
= 1523 123
= 6 1
+ 1 51
spec 15 1 497
spec 14 51 1556
+ 5 51
= 1 1558
= 1558 1
+ 1 0
s 1561
+ 5 0
s 1563
= 1564 171
add0 1
law 1566
refl 1562
law 1568
subst 1565 1561 1 1567 1569
addS 1 0
law 1571
subst 1560 1562 171 1570 1572
refl 1555
law 1574
subst 1559 1555 171 1573 1575
subst 1554 1555 1526 1557 1576
refl 1522
law 1578
subst 1553 171 1526 1577 1579
subst 1525 1527 1521 1552 1580
subst 1524 1522 1521 1581 1579
+ 51 107
+ 1583 1
+ 51 122
+ 1585 5
= 1586 1
+ 1585 1
= 1588 1542
+ 1528 1
+ 51 8
= 1590 1591
all 1592
spec 23 51 497
spec 1593 107 1594
spec 1589 1 1595
subst 1587 1531 1521 1540 1596
= 1509 13
= 206 1
+ 107 51
spec 1535 51 1536
+ 122 51
= 1 1602
= 1602 1
+ 107 0
s 1605
+ 122 0
s 1607
= 1608 171
add0 107
law 1610
refl 1606
law 1612
subst 1609 1605 107 1611 1613
addS 107 0
law 1615
subst 1604 1606 229 1614 1616
refl 1600
law 1618
subst 1603 1600 229 1617 1619
subst 1599 1600 1583 1601 1620
refl 341
law 1622
subst 1598 229 1583 1621 1623
subst 1510 1584 1521 1597 1624
subst 1510 1521 1522 1582 1625
subst 1519 171 5 1520 1626
subst 1510 130 17 1518 1627
mp 1464 1508 1628
intro 1629
mp 1507 497 1630
intro 1631
gen 1632
mp 174 1503 1633
intro 1634
dne 1635
mp 1467 497 1636
intro 1637
= 107 108
subst 881 1 0 497 1021
= 1 1605
+ 17 0
add0 17
law 1643
refl 1642
law 1645
subst 1641 1642 17 1644 1646
subst 1639 0 1 1640 1647
subst 527 25 5 497 1648
mp 37 497 1649
intro 1650
dne 1651
mp 1467 497 1652
intro 1653
mp 170 1638 1654
intro 1655
dne 1656
mp 1467 497 1657
intro 1658
gen 1659
mp 102 497 1660
intro 1661
dne 1662
intro 1663
intro 1664
gen 1665
gen 1666
mp 194 1501 1667
intro 1668
imp 190 89
= 8 154
imp 1671 89
all 1672
imp 1673 89
imp 1670 1674
all 1675
imp 184 1676
all 1677
imp 97 89
= 8 0
imp 1680 89
all 1681
imp 1682 89
imp 1679 1683
all 1684
ind 184
spec 97 1 497
mp 97 497 1687
intro 1688
dne 1689
intro 1690
gen 1691
mp 1685 1686 1692
= 25 229
imp 1694 89
all 1695
imp 1696 89
= 8 206
imp 1698 89
all 1699
imp 1700 89
spec 161 1 497
spec 160 17 1702
= 123 5
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
= 8 122
imp 1709 89
all 1710
imp 1711 89
imp 1708 1712
spec 1713 1 497
= 207 6
imp 1715 89
all 1716
imp 1717 89
imp 1707 1718
spec 161 17 497
spec 1719 1 1720
mp 116 1721 497
subst 1477 171 5 1520 1722
mp 1467 497 1723
intro 1724
mp 1440 1714 1725
mp 886 1703 1726
subst 1701 171 5 1520 1727
mp 1697 497 1728
intro 1729
gen 1730
mp 174 1503 1731
intro 1732
dne 1733
mp 1674 497 1734
intro 1735
= 8 229
imp 1737 89
all 1738
imp 1739 89
spec 97 6 497
subst 1740 0 1 1640 1741
mp 1674 497 1742
intro 1743
mp 170 1736 1744
intro 1745
dne 1746
intro 1747
gen 1748
intro 1749
gen 1750
mp 1678 1693 1751
mp 185 1669 1752
intro 1753
= 171 0
imp 1755 89
= 6 171
imp 1757 89
all 1758
imp 1759 89
imp 1756 1760
imp 176 1761
all 1762
= 0 0
imp 1764 89
= 0 171
imp 1766 89
all 1767
imp 1768 89
imp 1765 1769
ind 176
refl 0
law 1772
mp 1764 497 1773
intro 1774
dne 1775
intro 1776
mp 1770 1771 1777
= 171 171
spec 1758 1 497
refl 171
law 1781
mp 1779 1780 1782
intro 1783
intro 1784
intro 1785
gen 1786
mp 1763 1778 1787
mp 177 1754 1788
intro 1789
nz 1
law 1791
+ 5 171
= 1793 1563
+ 1 6
= 1795 1561
= 6 0
imp 1796 1797
+ 1 154
= 1799 13
= 154 5
imp 1800 1801
all 1802
spec 46 171 497
spec 1803 0 1804
spec 1798 5 1805
+ 17 6
= 1807 1
+ 154 5
= 1809 1
= 1 1642
add0 5
law 1812
refl 1563
law 1814
subst 1811 1563 5 1813 1815
subst 1810 5 1563 1816 497
+ 51 13
= 1 1809
+ 51 17
+ 1820 5
= 1821 1
+ 51 18
= 1823 1526
= 25 42
spec 15 5 497
spec 1825 1 1826
refl 1591
law 1828
subst 1824 8 13 1827 1829
+ 1820 1
+ 51 25
= 1831 1832
spec 1593 5 1594
spec 1833 1 1834
subst 1822 1591 1818 1830 1835
= 1809 13
= 154 1
spec 1825 51 1826
+ 17 51
= 1 1840
= 1840 1
s 1642
= 1843 171
refl 1564
law 1845
subst 1844 1563 5 1813 1846
addS 5 0
law 1848
subst 1842 1564 6 1847 1849
refl 1558
law 1851
subst 1841 1558 6 1850 1852
subst 1838 1558 1528 1839 1853
refl 7
law 1855
subst 1837 6 1528 1854 1856
subst 1810 1590 1818 1836 1857
subst 1819 7 1818 1858 1856
+ 5 1526
+ 17 1528
= 1861 1
+ 17 1526
= 1863 1832
+ 107 8
+ 5 108
= 1865 1866
all 1867
spec 34 5 497
spec 1868 51 1869
spec 1864 1 1870
subst 1862 1591 1818 1830 1871
= 1807 25
refl 1793
law 1874
subst 1873 171 1526 1577 1875
subst 1808 1860 1818 1872 1876
subst 1808 1818 7 1859 1877
subst 1808 7 1563 1817 1878
mp 1794 1806 1879
mp 1755 1792 1880
mp 89 497 1881
intro 1882
gen 1883
mp 165 497 1884
intro 1885
dne 1886
intro 1887
gen 1888
mp 168 1790 1889
intro 1890
= 341 154
imp 1892 89
all 1893
imp 1894 89
spec 1893 1 497
+ 229 5
= 1897 171
= 1 130
refl 25
law 1900
subst 1899 25 5 497 1901
subst 882 5 25 1902 1018
= 1897 1
+ 51 42
s 25
s 130
= 1 1907
= 1907 1
+ 42 51
+ 5 107
+ 1911 51
= 1912 1
+ 1 1820
= 1860 1591
spec 34 1 497
spec 33 51 1916
spec 1915 17 1917
+ 1 1840
+ 5 1600
= 1920 8
= 108 861
spec 15 17 497
spec 1922 51 1923
refl 1919
law 1925
subst 1921 1840 1820 1924 1926
+ 1911 1
= 1928 1866
spec 23 1 497
spec 22 17 1930
spec 1929 51 1931
subst 1913 1919 1914 1927 1932
subst 1913 1914 1905 1918 1933
s 42
= 1 1912
+ 42 0
s 1937
+ 1911 0
s 1939
= 1940 171
add0 42
law 1942
refl 1938
law 1944
subst 1941 1937 42 1943 1945
addS 42 0
law 1947
subst 1913 1938 1935 1946 1948
refl 1910
law 1950
subst 1936 1910 1935 1949 1951
= 1907 171
spec 1922 1 1923
refl 1906
law 1955
subst 1953 25 42 1954 1956
subst 1909 1935 1910 1952 1957
subst 1909 1910 1905 1934 1958
subst 1908 1906 1905 1959 1956
+ 1583 5
= 1961 1
+ 51 130
= 1963 1526
refl 1832
law 1965
subst 1964 25 42 1954 1966
= 1584 1531
spec 1593 17 1594
spec 1968 1 1969
subst 1962 1832 1905 1967 1970
= 1897 13
= 229 1
= 1 1600
= 1600 1
= 1606 171
refl 1843
law 1977
subst 1976 1642 17 1644 1978
addS 17 0
law 1980
subst 1975 1843 154 1979 1981
refl 1840
law 1983
subst 1974 1840 154 1982 1984
subst 1973 1840 1820 1924 1985
refl 155
law 1987
subst 1972 154 1820 1986 1988
subst 1904 1831 1905 1971 1989
subst 1904 1905 1906 1960 1990
subst 1898 25 5 1903 1991
mp 156 1896 1992
intro 1993
mp 1895 497 1994
intro 1995
gen 1996
mp 102 497 1997
intro 1998
dne 1999
intro 2000
gen 2001
gen 2002
mp 162 1891 2003
intro 2004
* 208 107
+ 2006 1
= 2007 141
imp 2008 89
all 2009
imp 2010 89
* 373 122
+ 2012 1
= 2013 2006
imp 2014 89
all 2015
imp 2016 89
* 5 107
* 122 1
+ 2018 2019
+ 2006 2020
= 2021 141
spec 2015 2020 497
* 17 122
+ 2024 64
+ 2012 2025
* 1 107
= 2026 2027
+ 208 5
+ 373 17
= 1 2030
refl 2029
law 2032
subst 2031 2029 122 497 2033
subst 826 122 2029 2034 828
* 2030 5
+ 2024 2036
+ 2012 2037
* 2030 1
= 2038 2039
= 1 1532
refl 108
law 2042
subst 2041 108 17 497 2043
subst 1511 17 108 2044 1517
= 2038 1
* 1 208
* 107 208
+ 2018 2048
+ 2047 2049
+ 64 2050
* 2029 108
* 2030 1532
= 1 2053
= 2053 1
+ 5 208
* 2056 861
+ 17 373
+ 5 122
* 2058 2059
= 2060 1
+ 64 2018
+ 2047 2048
+ 2062 2063
* 5 17
+ 2065 2024
* 5 373
* 122 373
+ 2067 2068
+ 2066 2069
= 2070 1
+ 2018 2063
+ 64 2072
+ 2024 2069
+ 2065 2074
+ 2065 1
= 2075 2076
+ 2067 1
+ 2024 2078
+ 2024 1
+ 2067 2080
= 2079 2081
+ 2048 8
+ 2048 1
+ 5 2084
= 2083 2085
all 2086
spec 34 2018 497
spec 2087 2047 2088
spec 2082 2048 2089
refl 2073
law 2091
subst 2077 2072 2050 2090 2092
+ 2066 1
+ 2065 2080
= 2094 2095
* 17 107
+ 2097 5
+ 2098 1
+ 2097 8
= 2099 2100
all 2101
spec 23 64 497
spec 2102 2018 2103
spec 2096 2063 2104
subst 2071 2073 2051 2093 2105
* 5 861
* 208 861
+ 2107 2108
* 17 2059
* 373 2059
+ 2110 2111
= 2112 1
+ 2062 2108
+ 2066 2111
= 2115 2094
= 2111 1
* 208 1
+ 2118 2006
* 373 5
+ 2120 2012
= 2121 1
+ 2047 2006
+ 2067 2012
= 2124 2078
* 373 1
* 1 373
= 2126 2127
spec 66 208 497
spec 2128 107 2129
refl 2123
law 2131
subst 2125 2006 2048 2130 2132
+ 1 2012
= 2121 2134
spec 2128 1 2129
refl 2119
law 2137
subst 2135 2118 2047 2136 2138
subst 2122 2123 2063 2133 2139
* 373 8
+ 2120 2126
= 2141 2142
* 692 8
* 692 5
* 692 1
+ 2145 2146
= 2144 2147
all 2148
spec 74 208 497
spec 2149 1 2150
spec 2143 107 2151
subst 2117 2119 2063 2140 2152
refl 2114
law 2154
subst 2116 2108 2063 2153 2155
+ 1 2111
= 2112 2157
= 2110 1
+ 59 2018
+ 69 2024
+ 1 2024
= 2161 2162
* 1 17
= 70 2164
spec 66 5 497
spec 2165 1 2166
refl 2160
law 2168
subst 2163 59 64 2167 2169
* 107 8
* 107 1
+ 143 2172
= 2171 2173
all 2174
spec 74 5 497
spec 2175 1 2176
spec 72 107 2177
subst 2159 2160 2062 2170 2178
refl 2109
law 2180
subst 2158 2107 2062 2179 2181
subst 2113 2114 2064 2156 2182
* 2058 1
+ 70 2126
= 2184 2185
* 130 1
+ 2172 59
= 2187 2188
all 2189
spec 80 5 497
spec 2190 208 2191
spec 2186 861 2192
subst 2061 2109 2064 2183 2193
subst 2061 2064 2051 2106 2194
* 2056 108
* 2058 1532
= 2197 2184
refl 2196
law 2199
subst 2198 108 861 1537 2200
* 1 1532
= 2053 2202
+ 373 1
+ 1 373
= 2204 2205
spec 15 208 497
spec 2206 5 2207
refl 2052
law 2209
subst 2203 2029 2056 2208 2210
subst 2055 2196 2057 2201 2211
subst 2055 2057 2051 2195 2212
subst 2054 2052 2051 2213 2210
+ 2047 2018
+ 64 2215
+ 2048 2216
+ 2067 2024
+ 2065 2218
+ 2068 2219
= 2220 1
+ 2048 2215
+ 64 2222
+ 2068 2218
+ 2065 2224
= 2225 2076
= 2224 1
+ 2048 2018
+ 2047 2228
+ 2068 2024
+ 2067 2230
= 2231 2078
+ 2068 1
+ 1 2068
= 2233 2234
spec 15 2048 497
spec 2235 2018 2236
refl 2229
law 2238
subst 2232 2228 2049 2237 2239
+ 2068 2078
+ 2067 2233
= 2241 2242
* 208 692
+ 2244 8
+ 2244 1
+ 5 2246
= 2245 2247
all 2248
spec 34 2048 497
spec 2249 2047 2250
spec 2243 2018 2251
subst 2227 2229 2050 2240 2252
refl 2223
law 2254
subst 2226 2222 2050 2253 2255
+ 2068 2076
+ 2065 2233
= 2257 2258
spec 2249 64 2250
spec 2259 2215 2260
subst 2221 2223 2051 2256 2261
* 2029 1
+ 2018 2263
+ 2048 2264
+ 2068 2037
= 2266 2233
= 2037 1
+ 64 2047
+ 2018 2269
+ 2065 2067
+ 2024 2271
= 2272 1
+ 2018 2047
+ 64 2274
+ 2024 2067
+ 2065 2276
= 2277 2076
= 2080 2162
spec 15 2018 497
spec 2279 2047 2280
refl 2275
law 2282
subst 2278 2274 2215 2281 2283
+ 2024 2076
= 2285 2095
spec 2087 64 2088
spec 2286 2047 2287
subst 2273 2275 2216 2284 2288
= 2037 2080
= 2036 1
* 2056 1
* 2058 5
= 2293 1
+ 59 2118
+ 69 2120
= 2296 1
+ 64 2118
+ 2065 2120
= 2299 2076
refl 2298
law 2301
subst 2300 2118 2047 2136 2302
+ 1 2120
= 2296 2304
refl 2295
law 2306
subst 2305 59 64 2167 2307
subst 2297 2298 2269 2303 2308
spec 2186 1 2192
subst 2294 2295 2269 2309 2310
= 2036 64
refl 2263
law 2313
subst 2312 2029 2056 2208 2314
subst 2291 2292 2269 2311 2315
refl 2264
law 2317
subst 2290 2263 2269 2316 2318
subst 2268 2270 2216 2289 2319
refl 2265
law 2321
subst 2267 2264 2216 2320 2322
+ 1 2037
= 2038 2324
+ 2006 2264
refl 2326
law 2327
subst 2325 2006 2048 2130 2328
subst 2046 2265 2217 2323 2329
subst 2046 2217 2051 2262 2330
subst 2046 2051 2052 2214 2331
subst 2040 108 17 2045 2332
subst 2028 2029 122 2035 2333
mp 2022 2023 2334
intro 2335
mp 2017 497 2336
intro 2337
gen 2338
mp 111 497 2339
intro 2340
dne 2341
mp 2011 497 2342
intro 2343
gen 2344
mp 126 497 2345
intro 2346
dne 2347
intro 2348
intro 2349
gen 2350
gen 2351
gen 2352
gen 2353
mp 153 2005 2354
intro 2355
+ 208 107
+ 2357 1
= 2358 128
imp 2359 89
all 2360
imp 2361 89
+ 373 122
+ 2363 1
= 2364 2357
imp 2365 89
all 2366
imp 2367 89
+ 2357 8
= 2369 128
spec 2366 8 497
+ 2363 18
= 2372 861
+ 2030 1
= 2372 2374
= 2372 1
+ 107 208
+ 5 2377
+ 1 2378
+ 2029 108
+ 2030 1532
= 1 2381
= 2381 1
+ 2056 861
+ 2058 2059
= 2385 1
+ 1 2377
+ 5 2387
spec 1868 1 1869
spec 32 2377 2389
+ 208 861
+ 5 2391
+ 373 2059
+ 17 2393
= 2394 25
= 2393 1
+ 1 2357
+ 5 2363
= 2398 8
spec 2206 107 2207
refl 2397
law 2401
subst 2399 2357 2377 2400 2402
+ 373 8
+ 5 2204
= 2404 2405
+ 692 8
+ 692 1
+ 5 2408
= 2407 2409
all 2410
spec 34 208 497
spec 2411 1 2412
spec 2406 107 2413
subst 2396 2397 2387 2403 2414
refl 2392
law 2416
subst 2395 2391 2387 2415 2417
+ 2058 1
+ 17 2204
= 2419 2420
+ 130 1
= 2422 1865
all 2423
spec 23 5 497
spec 2424 208 2425
spec 2421 861 2426
subst 2386 2392 2388 2418 2427
subst 2386 2388 2379 2390 2428
+ 2056 108
+ 2058 1532
= 2431 2419
refl 2430
law 2433
subst 2432 108 861 1537 2434
+ 1 1532
= 2381 2436
refl 2380
law 2438
subst 2437 2029 2056 2208 2439
subst 2383 2430 2384 2435 2440
subst 2383 2384 2379 2429 2441
subst 2382 2380 2379 2442 2439
+ 2377 13
+ 122 373
+ 2445 412
= 2446 1
+ 1 2056
+ 107 2448
+ 5 2058
+ 122 2450
= 2451 1
+ 107 2056
+ 1 2453
+ 122 2058
+ 5 2455
= 2456 8
+ 122 25
+ 17 123
= 2458 2459
spec 1548 5 1549
spec 2460 208 2461
refl 2454
law 2463
subst 2457 2453 2378 2462 2464
+ 122 8
+ 5 123
= 2466 2467
spec 1548 1 1549
spec 2468 2056 2469
subst 2452 2454 2379 2465 2470
+ 208 13
+ 107 2472
+ 373 412
+ 122 2474
= 2475 123
= 2474 1
+ 1 2029
+ 5 2030
= 2479 8
refl 2478
law 2481
subst 2480 2029 2056 2208 2482
spec 2406 5 2413
subst 2477 2478 2448 2483 2484
refl 2473
law 2486
subst 2476 2472 2448 2485 2487
+ 2445 1
+ 122 2204
= 2489 2490
+ 2029 1
= 2492 1544
all 2493
spec 23 107 497
spec 2494 208 2495
spec 2491 13 2496
subst 2447 2473 2449 2488 2497
subst 2447 2449 2379 2471 2498
+ 2377 8
+ 2445 18
= 2501 2489
refl 2500
law 2503
subst 2502 8 13 1827 2504
+ 1 18
= 2372 2506
refl 2369
law 2508
subst 2507 2357 2377 2400 2509
subst 2376 2500 2444 2505 2510
subst 2376 2444 2379 2499 2511
subst 2376 2379 2380 2443 2512
subst 2375 108 17 2045 2513
subst 2373 2029 122 2035 2514
mp 2370 2371 2515
intro 2516
mp 2368 497 2517
intro 2518
gen 2519
mp 111 497 2520
intro 2521
dne 2522
mp 2362 497 2523
intro 2524
gen 2525
mp 126 497 2526
intro 2527
dne 2528
intro 2529
intro 2530
gen 2531
gen 2532
gen 2533
gen 2534
mp 140 2356 2535
intro 2536
= 123 17
imp 2538 89
all 2539
imp 2540 89
= 1545 107
imp 2542 89
all 2543
imp 2544 89
= 2466 17
spec 2543 8 497
+ 208 18
= 2548 1
= 2548 13
= 1 122
+ 208 17
= 1 2552
refl 1532
law 2554
subst 2553 1532 107 497 2555
refl 107
law 2557
subst 2551 107 1532 2556 2558
+ 1 2059
+ 1532 1
+ 2552 5
= 1 2562
= 2562 1
+ 2059 1
+ 17 208
+ 2566 5
= 2567 1
+ 5 860
spec 32 122 2389
+ 17 2029
= 2571 25
= 1545 865
spec 15 122 497
spec 2573 1 2574
refl 2467
law 2576
subst 2572 123 860 2575 2577
+ 2566 1
+ 17 1545
= 2579 2580
spec 2424 122 2425
spec 2581 1 2582
subst 2568 2467 2569 2578 2583
subst 2568 2569 2560 2570 2584
= 2562 13
spec 2573 5 2574
refl 2561
law 2588
subst 2586 1532 2059 2587 2589
subst 2564 2565 2560 2585 2590
subst 2563 2561 2560 2591 2589
+ 122 13
+ 208 412
= 2594 1
+ 5 2552
= 2596 8
refl 2436
law 2598
subst 2597 1532 2059 2587 2599
all 2406
spec 34 122 497
spec 2601 1 2602
spec 1547 5 2603
subst 2595 2436 2560 2600 2604
= 2548 1545
refl 2466
law 2607
subst 2606 8 13 1827 2608
subst 2549 2593 2560 2605 2609
subst 2549 2560 2561 2592 2610
subst 2550 1532 107 2559 2611
subst 2549 108 17 2045 2612
mp 2546 2547 2613
intro 2614
mp 2545 497 2615
intro 2616
gen 2617
mp 111 497 2618
intro 2619
dne 2620
mp 2541 497 2621
intro 2622
gen 2623
mp 111 497 2624
intro 2625
dne 2626
intro 2627
intro 2628
gen 2629
gen 2630
gen 2631
mp 121 2537 2632
intro 2633
= 1563 1
spec 101 0 497
= 1642 1
subst 2637 5 1 497 1813
mp 2635 2636 2638
intro 2639
intro 2640
gen 2641
gen 2642
mp 106 2634 2643
intro 2644
spec 95 1 497
spec 3 1 497
mp 3 2646 2647
intro 2648
gen 2649
mp 98 2645 2650
intro 2651
= 1561 1
spec 90 0 497
mp 2653 2654 1567
intro 2655
gen 2656
mp 93 2652 2657
intro 2658
* 69 171
* 5 171
* 17 2661
= 2660 2662
imp 84 2663
all 2664
* 59 0
* 1 0
* 5 2667
= 2666 2668
ind 84
* 69 0
= 2671 1
= 0 1
* 5 0
* 17 0
= 2675 70
= 1 2674
mul0 1
law 2678
refl 2667
law 2680
subst 2677 2667 0 2679 2681
refl 2674
law 2683
subst 2676 0 2667 2682 2684
= 1 2675
mul0 5
law 2687
subst 2686 2674 0 2688 2684
subst 2673 2674 2668 2685 2689
mul0 59
law 2691
subst 2672 0 2668 2690 2692
mp 2669 2670 2693
* 107 17
* 2695 6
= 2696 1
+ 82 69
* 2695 5
+ 2699 2695
= 2700 1
+ 83 69
* 107 69
+ 2703 2695
= 2704 1
+ 59 5
* 17 2706
+ 69 17
* 107 2708
= 2709 2172
* 17 6
= 1 2711
mulS 5 1
law 2713
refl 2661
law 2715
subst 2712 2661 2706 2714 2716
refl 2707
law 2718
subst 2710 2706 2661 2717 2719
= 1 2709
+ 69 1
* 107 2722
+ 2703 2172
= 2723 2724
* 122 8
* 122 5
+ 2727 2019
= 2726 2728
all 2729
spec 74 17 497
spec 2730 59 2731
spec 2725 5 2732
subst 2721 2707 2702 2733 2719
subst 2705 2707 2662 2720 2734
+ 1 2695
= 2700 2736
refl 2698
law 2738
subst 2737 82 83 497 2739
subst 2701 2702 2662 2735 2740
mulS 69 1
law 2742
subst 2697 2698 2662 2741 2743
intro 2744
gen 2745
mp 2665 2694 2746
gen 2747
gen 2748
mp 87 2659 2749
intro 2750
+ 107 17
* 2752 5
= 2753 1
* 1 18
* 5 2752
= 2756 1
+ 2164 64
+ 2018 2065
= 2759 1
+ 70 64
+ 143 2065
+ 143 1
= 2762 2763
spec 66 1 497
spec 65 5 2765
refl 2761
law 2767
subst 2764 64 59 2766 2768
+ 1 2065
= 2759 2770
spec 65 17 2765
refl 2758
law 2773
subst 2771 2164 70 2772 2774
subst 2760 2761 77 2769 2775
* 5 108
+ 2018 59
= 2777 2778
spec 74 1 497
spec 73 17 2780
spec 2779 5 2781
subst 2757 2758 77 2776 2782
* 2752 1
* 1 2752
= 2784 2785
spec 66 18 497
spec 2786 1 2787
subst 2754 2755 77 2783 2788
gen 2789
gen 2790
gen 2791
mp 81 2751 2792
intro 2793
* 17 1793
* 17 171
+ 69 2796
= 2795 2797
imp 72 2798
all 2799
* 5 1561
+ 59 2674
= 2801 2802
ind 72
* 17 1563
= 2805 1
= 69 1
+ 59 0
+ 69 0
= 2809 2722
refl 2808
law 2811
subst 2810 0 2674 2689 2812
= 1 2809
add0 59
law 2815
subst 2814 2808 59 2816 2812
subst 2807 2808 2802 2813 2817
= 2805 70
refl 2801
law 2820
subst 2819 1561 1 1567 2821
subst 2806 59 2802 2818 2822
mp 2803 2804 2823
* 107 1807
= 2825 1
* 17 9
s 18
* 107 2828
= 2829 1
+ 68 17
* 107 18
+ 2832 107
= 2833 1
+ 71 17
+ 2695 143
+ 2836 107
= 2837 1
+ 70 17
+ 69 2839
+ 143 107
+ 2695 2841
+ 2695 1
= 2842 2843
* 107 6
= 1 2845
mulS 17 1
law 2847
refl 2796
law 2849
subst 2846 2796 2839 2848 2850
refl 2840
law 2852
subst 2844 2839 2796 2851 2853
+ 2836 1
+ 2695 2763
= 2855 2856
* 122 107
+ 2858 5
+ 2859 1
+ 2858 8
= 2860 2861
all 2862
spec 23 69 497
spec 2863 70 2864
spec 2857 17 2865
subst 2838 2840 2797 2854 2866
= 2833 861
refl 2831
law 2869
subst 2868 68 71 497 2870
subst 2834 2835 2797 2867 2871
mulS 17 8
law 2873
subst 2830 2831 2797 2872 2874
= 2825 2172
addS 5 1
law 2877
refl 2795
law 2879
subst 2876 1793 9 2878 2880
subst 2826 2827 2797 2875 2881
intro 2882
gen 2883
mp 2800 2824 2884
gen 2885
gen 2886
mp 75 2794 2887
intro 2888
* 171 5
= 2661 2890
imp 65 2891
all 2892
= 2667 48
ind 65
= 2674 1
* 0 5
= 1 2897
spec 49 1 497
refl 48
law 2900
subst 2898 48 0 2899 2901
subst 2896 0 48 2902 2679
mp 2894 2895 2903
= 2711 1
= 2708 1
+ 64 5
* 6 17
= 1 2908
spec 62 1 497
spec 61 5 2910
refl 2890
law 2912
subst 2909 2890 2907 2911 2913
= 2708 42
refl 2706
law 2916
subst 2915 59 64 497 2917
subst 2906 2907 2890 2914 2918
subst 2905 2706 2890 2919 2714
intro 2920
gen 2921
mp 2893 2904 2922
gen 2923
mp 67 2889 2924
intro 2925
* 6 171
+ 2661 171
= 2927 2928
imp 61 2929
all 2930
* 171 0
+ 2667 0
= 2932 2933
ind 61
* 6 0
= 2936 1
+ 2674 0
= 1 2938
add0 2667
law 2940
refl 2933
law 2942
subst 2939 2933 2667 2941 2943
subst 2673 2667 2933 2944 2682
mul0 171
law 2946
subst 2937 0 2933 2945 2947
mp 2934 2935 2948
* 154 6
= 2950 1
+ 58 6
* 154 5
+ 2953 154
= 2954 1
+ 60 6
+ 69 5
+ 2957 154
= 2958 1
+ 60 5
s 2960
+ 2957 17
s 2962
= 2963 1
+ 2706 1
s 2965
+ 2708 5
s 2967
= 2968 1
+ 2706 171
+ 2708 6
= 2971 1795
refl 2970
law 2973
subst 2972 2706 2661 2717 2974
= 1 2971
addS 2706 1
law 2977
subst 2976 2970 2966 2978 2974
subst 2969 2970 2928 2975 2979
= 2963 171
+ 2957 1
+ 2722 5
= 2982 2983
+ 2695 5
+ 2985 1
+ 2843 5
= 2986 2987
all 2988
spec 29 59 497
spec 2989 1 2990
spec 2984 5 2991
refl 2961
law 2993
subst 2981 2960 2965 2992 2994
subst 2964 2966 2928 2980 2995
addS 60 5
law 2997
subst 2959 2961 2928 2996 2998
= 2954 1799
refl 2952
law 3001
subst 3000 58 60 497 3002
subst 2955 2956 2928 2999 3003
mulS 6 1
law 3005
subst 2951 2952 2928 3004 3006
intro 3007
gen 3008
mp 2931 2949 3009
gen 3010
mp 63 2926 3011
intro 3012
* 51 171
= 3014 171
imp 56 3015
all 3016
* 51 0
= 3018 0
ind 56
mul0 51
law 3021
mp 3019 3020 3022
* 51 6
= 3024 1
+ 55 51
+ 326 51
= 3027 1
+ 55 0
s 3029
+ 326 0
s 3031
= 3032 1
s 55
= 327 171
refl 3034
law 3036
subst 3035 55 1 497 3037
= 3032 171
add0 55
law 3040
refl 3030
law 3042
subst 3039 3029 55 3041 3043
subst 3033 3034 171 3038 3044
addS 55 0
law 3046
subst 3028 3030 171 3045 3047
mulS 51 1
law 3049
subst 3025 3026 171 3048 3050
intro 3051
gen 3052
mp 3017 3023 3053
mp 57 3013 3054
intro 3055
* 5 51
= 3057 1
+ 2667 1
+ 2674 5
= 3060 1
= 3060 13
refl 3059
law 3063
subst 3062 2667 0 2679 3064
subst 3061 2 1 2647 3065
mulS 1 0
law 3067
subst 3058 3059 1 3066 3068
gen 3069
mp 54 3056 3070
intro 3071
* 0 171
= 3073 0
imp 49 3074
all 3075
* 0 0
= 3077 0
ind 49
mul0 0
law 3080
mp 3078 3079 3081
* 0 6
= 3083 1
+ 48 0
+ 2897 0
= 3086 1
add0 48
law 3088
subst 3087 48 0 497 3089
mulS 0 1
law 3091
subst 3084 3085 0 3090 3092
intro 3093
gen 3094
mp 3076 3082 3095
mp 50 3072 3096
intro 3097
= 108 25
imp 3099 857
= 123 8
= 122 5
imp 3101 3102
all 3103
spec 40 17 497
spec 3104 5 3105
spec 3100 1 3106
= 130 1
= 1911 1
spec 14 5 1556
subst 3109 13 8 3110 497
subst 3108 42 8 3111 1954
mp 36 3107 3112
intro 3113
gen 3114
gen 3115
gen 3116
mp 47 3098 3117
intro 3118
+ 17 171
= 3120 1793
imp 3121 37
imp 38 3122
all 3123
= 1563 1561
imp 3125 99
ind 38
subst 2637 1561 1 1567 497
subst 681 1563 1 3128 1816
intro 3129
mp 3126 3127 3130
= 1906 9
inj 25 8
law 3133
+ 107 6
= 3135 1
subst 3136 1793 9 2878 497
= 1 3135
addS 17 1
law 3139
refl 3120
law 3141
subst 3138 3120 1906 3140 3142
subst 1909 3120 9 3137 3143
mp 3132 3134 3144
mp 36 497 3145
intro 3146
intro 3147
gen 3148
mp 3124 3131 3149
gen 3150
gen 3151
mp 41 3119 3152
intro 3153
+ 107 18
= 3155 1
+ 2752 5
= 3157 1
+ 412 1
+ 17 107
+ 3160 1
+ 17 108
= 3161 3162
spec 2424 17 2425
spec 3163 1 3164
= 3157 13
spec 1922 5 1923
refl 19
law 3168
subst 3166 18 412 3167 3169
subst 3158 3159 31 3165 3170
= 1 3157
+ 2752 1
+ 107 25
= 3173 3174
= 2561 2466
all 3176
spec 23 17 497
spec 3177 5 3178
spec 3175 1 3179
subst 3172 19 20 3180 3169
subst 3156 19 31 3171 3181
gen 3182
gen 3183
gen 3184
mp 35 3154 3185
intro 3186
+ 17 13
+ 130 17
= 1 3189
spec 3177 1 3178
spec 2423 5 3191
refl 26
law 3193
subst 3190 26 3188 3192 3194
= 3155 108
refl 20
law 3197
subst 3196 8 13 1827 3198
subst 3156 3188 26 3195 3199
subst 3158 20 26 3200 3180
gen 3201
gen 3202
gen 3203
mp 30 3187 3204
intro 3205
+ 18 171
+ 17 1793
= 3207 3208
imp 21 3209
all 3210
+ 8 0
+ 5 1561
= 3212 3213
ind 21
+ 18 0
= 3216 1
= 18 25
= 1 1563
refl 1561
law 3220
subst 3219 1561 1 1567 3221
refl 8
law 3223
subst 3218 1 1561 3222 3224
add0 8
law 3226
subst 3217 8 3213 3225 3227
mp 3214 3215 3228
+ 2752 6
= 3230 1
s 19
s 3157
= 3233 1
s 20
s 3155
= 3236 1
+ 17 9
+ 107 2828
= 3239 108
= 1 1807
subst 3241 1793 9 2878 1875
refl 3238
law 3243
subst 3240 9 1793 3242 3244
= 1 3239
addS 17 8
law 3247
subst 3246 3238 3235 3248 3244
subst 3237 3238 3208 3245 3249
= 3233 171
refl 3232
law 3252
subst 3251 19 20 497 3253
subst 3234 3235 3208 3250 3254
addS 18 1
law 3256
subst 3231 3232 3208 3255 3257
intro 3258
gen 3259
mp 3211 3229 3260
gen 3261
gen 3262
mp 24 3206 3263
intro 3264
+ 171 5
= 1793 3266
imp 14 3267
all 3268
= 1561 2
ind 14
+ 0 5
= 1 3272
refl 2
law 3274
subst 3273 2 1 2647 3275
subst 2635 1 2 3276 1567
mp 3270 3271 3277
= 2828 1
s 13
+ 6 17
= 1 3281
spec 11 1 497
spec 10 5 3283
refl 3266
law 3285
subst 3282 3266 3280 3284 3286
= 2828 171
refl 9
law 3289
subst 3288 8 13 497 3290
subst 3279 3280 3266 3287 3291
subst 1808 9 3266 3292 2878
intro 3293
gen 3294
mp 3269 3278 3295
gen 3296
mp 16 3265 3297
intro 3298
+ 6 171
s 1793
= 3300 3301
imp 10 3302
all 3303
+ 171 0
= 3305 1562
ind 10
+ 6 0
= 3308 1
subst 1757 1 1561 3222 1782
add0 171
law 3311
subst 3309 171 1562 3310 3312
mp 3306 3307 3313
+ 154 6
= 3315 1
s 7
s 1809
= 3318 1
s 9
s 2828
= 3321 171
refl 3320
law 3323
subst 3322 9 1793 3242 3324
= 3318 171
refl 3317
law 3327
subst 3326 7 9 497 3328
subst 3319 3320 3301 3325 3329
addS 6 1
law 3331
subst 3316 3317 3301 3330 3332
intro 3333
gen 3334
mp 3304 3314 3335
gen 3336
mp 12 3299 3337
intro 3338
+ 0 171
= 3340 171
imp 3 3341
all 3342
+ 0 0
= 3344 0
ind 3
add0 0
law 3347
mp 3345 3346 3348
+ 0 6
= 3350 1
s 2
s 3272
= 3353 171
refl 3352
law 3355
subst 3354 2 1 497 3356
addS 0 1
law 3358
subst 3351 3352 171 3357 3359
intro 3360
gen 3361
mp 3343 3349 3362
mp 4 3339 3363"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = 0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n5) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n5) * n1))) + n14)) → False)) → False) → False)) → False) → (((((n13 + n12) = n14) → False) → ((n14 + n12) = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = 0)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n5)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n5) * n1))) + n14)))) ∧ ((((n13 + n12) = n14) → False) → ((n14 + n12) = n13)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n7))))))))))))))) → (n2 = (Nat.succ 0)))))) :=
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
