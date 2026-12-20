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
= 51 5
imp 210 9
all 211
imp 212 9
= 44 26
imp 214 9
all 215
imp 216 9
v n7
* 27 218
s 219
= 51 220
imp 221 9
all 222
imp 223 9
v n8
* 3 220
+ 226 13
= 225 227
imp 228 9
all 229
imp 230 9
imp 231 9
imp 224 232
imp 233 9
* 24 218
s 235
= 44 236
imp 237 9
all 238
imp 239 9
* 3 236
+ 241 5
= 225 242
imp 243 9
all 244
imp 245 9
imp 246 9
imp 240 247
imp 248 9
+ 5 0
= 250 3
imp 251 9
+ 3 0
= 253 5
imp 252 254
imp 255 9
imp 249 256
imp 257 9
imp 258 9
imp 234 259
imp 260 9
imp 261 9
all 262
imp 263 9
imp 264 9
all 265
imp 266 9
imp 267 9
imp 217 268
imp 213 269
all 270
all 271
= 3 0
imp 273 9
imp 272 274
imp 209 275
all 276
all 277
all 278
all 279"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
= 7 17
imp 207 80
all 208
imp 209 80
imp 191 210
all 211
all 212
s 118
+ 214 1
v n5
s 216
= 215 217
imp 218 80
all 219
imp 220 80
* 214 5
+ 222 103
= 223 216
* 214 1
+ 225 17
= 226 216
imp 227 195
imp 224 228
imp 221 229
all 230
all 231
all 232
all 233
all 234
all 235
s 103
= 160 237
imp 238 80
all 239
imp 240 80
* 237 1
+ 242 17
= 243 118
imp 244 80
all 245
imp 246 80
imp 247 80
imp 241 248
imp 249 80
= 7 237
imp 251 80
all 252
imp 253 80
+ 242 5
= 255 118
imp 256 80
all 257
imp 258 80
imp 259 80
imp 254 260
imp 261 80
imp 262 95
imp 250 263
all 264
all 265
all 266
all 267
* 159 103
s 269
= 7 270
imp 271 80
all 272
imp 273 80
* 1 270
+ 275 5
= 118 276
imp 277 80
all 278
imp 279 80
imp 280 80
imp 274 281
imp 282 80
* 270 1
+ 284 5
= 285 118
imp 286 80
all 287
imp 288 80
imp 289 80
imp 274 290
imp 291 80
imp 283 292
all 293
all 294
all 295
all 296
* 237 118
s 298
= 160 299
imp 300 80
all 301
imp 302 80
* 1 299
+ 304 17
= 216 305
imp 306 80
all 307
imp 308 80
imp 309 80
imp 303 310
imp 311 80
= 7 299
imp 313 80
all 314
imp 315 80
+ 304 5
= 216 317
imp 318 80
all 319
imp 320 80
imp 321 80
imp 316 322
imp 323 80
imp 324 95
imp 312 325
all 326
all 327
all 328
all 329
all 330
s 51
+ 332 1
* 51 5
s 334
= 333 335
imp 336 80
all 337
imp 338 80
* 1 335
+ 340 51
= 17 341
imp 342 80
all 343
imp 344 80
imp 345 80
imp 339 346
imp 347 80
+ 237 1
= 349 335
imp 350 80
all 351
imp 352 80
+ 340 103
= 17 354
imp 355 80
all 356
imp 357 80
imp 358 80
imp 353 359
imp 360 80
= 7 0
imp 362 80
all 363
imp 364 80
* 217 5
s 366
= 349 367
imp 368 80
all 369
imp 370 80
* 1 367
+ 372 103
= 17 373
imp 374 80
all 375
imp 376 80
imp 377 80
imp 371 378
imp 379 80
v n6
= 7 381
imp 382 80
all 383
imp 384 80
v n14
* 217 386
s 387
= 160 388
imp 389 80
all 390
imp 391 80
v n15
* 1 388
+ 394 17
= 393 395
imp 396 80
all 397
imp 398 80
imp 399 80
imp 392 400
imp 401 80
v n10
s 403
* 404 386
s 405
= 7 406
imp 407 80
all 408
imp 409 80
* 1 406
+ 411 5
= 393 412
imp 413 80
all 414
imp 415 80
imp 416 80
imp 410 417
imp 418 80
+ 5 17
= 420 1
imp 421 80
= 42 5
imp 422 423
imp 424 80
imp 419 425
imp 426 80
imp 427 80
imp 402 428
imp 429 80
imp 430 80
all 431
imp 432 80
imp 433 80
all 434
imp 435 80
s 66
+ 437 1
s 237
* 439 118
s 440
= 438 441
imp 442 80
all 443
imp 444 80
* 1 441
+ 446 66
= 216 447
imp 448 80
all 449
imp 450 80
imp 451 80
imp 445 452
imp 453 80
imp 454 80
imp 436 455
imp 456 80
imp 457 80
imp 312 458
imp 459 80
imp 460 80
all 461
imp 462 80
imp 463 80
all 464
imp 465 80
imp 385 466
all 467
imp 468 80
imp 380 469
imp 470 80
imp 471 80
imp 348 472
imp 473 80
imp 474 80
all 475
imp 476 80
imp 477 80
all 478
imp 479 80
imp 480 455
imp 481 80
imp 482 80
imp 312 483
imp 484 80
imp 485 80
all 486
imp 487 80
imp 488 80
all 489
imp 490 80
imp 365 491
all 492
imp 493 80
imp 361 494
imp 495 80
imp 496 80
imp 348 497
imp 498 80
imp 499 80
all 500
imp 501 80
imp 502 80
all 503
imp 504 80
= 1 51
imp 505 506
all 507
all 508
all 509
s 214
* 511 5
s 512
= 349 513
imp 514 80
all 515
imp 516 80
* 1 513
+ 518 103
= 17 519
imp 520 80
all 521
imp 522 80
imp 523 80
imp 517 524
imp 525 80
= 7 217
imp 527 80
all 528
imp 529 80
* 217 393
s 531
= 160 532
imp 533 80
all 534
imp 535 80
v n16
* 1 532
+ 538 17
= 537 539
imp 540 80
all 541
imp 542 80
imp 543 80
imp 536 544
imp 545 80
* 404 393
s 547
= 7 548
imp 549 80
all 550
imp 551 80
* 1 548
+ 553 5
= 537 554
imp 555 80
all 556
imp 557 80
imp 558 80
imp 552 559
imp 560 80
imp 561 425
imp 562 80
imp 563 80
imp 546 564
imp 565 80
imp 566 80
all 567
imp 568 80
imp 569 80
all 570
imp 571 80
imp 572 455
imp 573 80
imp 574 80
imp 312 575
imp 576 80
imp 577 80
all 578
imp 579 80
imp 580 80
all 581
imp 582 80
imp 385 583
all 584
imp 585 80
imp 380 586
imp 587 80
imp 588 80
imp 348 589
imp 590 80
imp 591 80
all 592
imp 593 80
imp 594 80
all 595
imp 596 80
imp 597 455
imp 598 80
imp 599 80
imp 312 600
imp 601 80
imp 602 80
all 603
imp 604 80
imp 605 80
all 606
imp 607 80
imp 530 608
all 609
imp 610 80
imp 526 611
imp 612 80
imp 613 80
imp 348 614
imp 615 80
imp 616 80
all 617
imp 618 80
imp 619 80
all 620
imp 621 80
s 381
* 623 5
s 624
= 215 625
imp 626 80
all 627
imp 628 80
* 1 625
+ 630 118
= 17 631
imp 632 80
all 633
imp 634 80
imp 635 80
imp 629 636
imp 637 80
v n7
= 7 639
imp 640 80
all 641
imp 642 80
v n17
* 217 644
s 645
= 160 646
imp 647 80
all 648
imp 649 80
v n18
* 1 646
+ 652 17
= 651 653
imp 654 80
all 655
imp 656 80
imp 657 80
imp 650 658
imp 659 80
* 404 644
s 661
= 7 662
imp 663 80
all 664
imp 665 80
* 1 662
+ 667 5
= 651 668
imp 669 80
all 670
imp 671 80
imp 672 80
imp 666 673
imp 674 80
imp 675 425
imp 676 80
imp 677 80
imp 660 678
imp 679 80
imp 680 80
all 681
imp 682 80
imp 683 80
all 684
imp 685 80
imp 686 455
imp 687 80
imp 688 80
imp 312 689
imp 690 80
imp 691 80
all 692
imp 693 80
imp 694 80
all 695
imp 696 80
imp 385 697
all 698
imp 699 80
imp 380 700
imp 701 80
imp 702 80
imp 348 703
imp 704 80
imp 705 80
all 706
imp 707 80
imp 708 80
all 709
imp 710 80
imp 711 455
imp 712 80
imp 713 80
imp 312 714
imp 715 80
imp 716 80
all 717
imp 718 80
imp 719 80
all 720
imp 721 80
imp 643 722
all 723
imp 724 80
imp 638 725
imp 726 80
imp 727 80
imp 348 728
imp 729 80
imp 730 80
all 731
imp 732 80
imp 733 80
all 734
imp 735 80
= 349 625
imp 737 80
all 738
imp 739 80
+ 630 103
= 17 741
imp 742 80
all 743
imp 744 80
imp 745 80
imp 740 746
imp 747 80
v n12
* 217 749
s 750
= 160 751
imp 752 80
all 753
imp 754 80
v n13
* 1 751
+ 757 17
= 756 758
imp 759 80
all 760
imp 761 80
imp 762 80
imp 755 763
imp 764 80
v n11
s 766
* 767 749
s 768
= 7 769
imp 770 80
all 771
imp 772 80
* 1 769
+ 774 5
= 756 775
imp 776 80
all 777
imp 778 80
imp 779 80
imp 773 780
imp 781 80
imp 782 425
imp 783 80
imp 784 80
imp 765 785
imp 786 80
imp 787 80
all 788
imp 789 80
imp 790 80
all 791
imp 792 80
imp 793 455
imp 794 80
imp 795 80
imp 312 796
imp 797 80
imp 798 80
all 799
imp 800 80
imp 801 80
all 802
imp 803 80
imp 643 804
all 805
imp 806 80
imp 748 807
imp 808 80
imp 809 80
imp 348 810
imp 811 80
imp 812 80
all 813
imp 814 80
imp 815 80
all 816
imp 817 80
= 17 56
imp 819 80
imp 818 820
imp 821 80
imp 822 80
imp 736 823
imp 824 80
imp 825 80
all 826
imp 827 80
imp 828 80
all 829
imp 830 80
imp 622 831
all 832
all 833
all 834
all 835
= 56 0
imp 837 80
= 5 0
imp 839 80
imp 838 840
all 841
all 842
imp 164 99
all 844
all 845
imp 838 183
all 847
all 848
* 217 403
s 850
= 160 851
imp 852 80
all 853
imp 854 80
* 1 851
+ 856 17
= 766 857
imp 858 80
all 859
imp 860 80
imp 861 80
imp 855 862
imp 863 80
v n9
s 865
* 866 403
s 867
= 7 868
imp 869 80
all 870
imp 871 80
* 1 868
+ 873 5
= 766 874
imp 875 80
all 876
imp 877 80
imp 878 80
imp 872 879
imp 880 80
imp 881 425
imp 882 80
imp 883 80
imp 864 884
imp 885 80
imp 886 80
all 887
imp 888 80
imp 889 80
all 890
imp 891 80
imp 892 455
imp 893 80
imp 894 80
imp 312 895
imp 896 80
imp 897 80
all 898
imp 899 80
imp 900 80
all 901
imp 902 80
imp 365 903
all 904
imp 905 80
imp 361 906
imp 907 80
imp 908 80
imp 348 909
imp 910 80
imp 911 80
all 912
imp 913 80
imp 914 80
all 915
imp 916 80
imp 917 506
all 918
all 919
all 920
all 921
* 217 766
s 923
= 160 924
imp 925 80
all 926
imp 927 80
* 1 924
+ 929 17
= 749 930
imp 931 80
all 932
imp 933 80
imp 934 80
imp 928 935
imp 936 80
* 404 766
s 938
= 7 939
imp 940 80
all 941
imp 942 80
* 1 939
+ 944 5
= 749 945
imp 946 80
all 947
imp 948 80
imp 949 80
imp 943 950
imp 951 80
imp 952 425
imp 953 80
imp 954 80
imp 937 955
imp 956 80
imp 957 80
all 958
imp 959 80
imp 960 80
all 961
imp 962 80
imp 963 455
imp 964 80
imp 965 80
imp 312 966
imp 967 80
imp 968 80
all 969
imp 970 80
imp 971 80
all 972
imp 973 80
imp 530 974
all 975
imp 976 80
imp 526 977
imp 978 80
imp 979 80
imp 348 980
imp 981 80
imp 982 80
all 983
imp 984 80
imp 985 80
all 986
imp 987 80
* 217 756
s 989
= 160 990
imp 991 80
all 992
imp 993 80
* 1 990
+ 995 17
= 386 996
imp 997 80
all 998
imp 999 80
imp 1000 80
imp 994 1001
imp 1002 80
s 749
* 1004 756
s 1005
= 7 1006
imp 1007 80
all 1008
imp 1009 80
* 1 1006
+ 1011 5
= 386 1012
imp 1013 80
all 1014
imp 1015 80
imp 1016 80
imp 1010 1017
imp 1018 80
imp 1019 425
imp 1020 80
imp 1021 80
imp 1003 1022
imp 1023 80
imp 1024 80
all 1025
imp 1026 80
imp 1027 80
all 1028
imp 1029 80
imp 1030 455
imp 1031 80
imp 1032 80
imp 312 1033
imp 1034 80
imp 1035 80
all 1036
imp 1037 80
imp 1038 80
all 1039
imp 1040 80
imp 643 1041
all 1042
imp 1043 80
imp 638 1044
imp 1045 80
imp 1046 80
imp 348 1047
imp 1048 80
imp 1049 80
all 1050
imp 1051 80
imp 1052 80
all 1053
imp 1054 80
v n8
* 623 1056
s 1057
= 160 1058
imp 1059 80
all 1060
imp 1061 80
* 1 1058
+ 1063 17
= 865 1064
imp 1065 80
all 1066
imp 1067 80
imp 1068 80
imp 1062 1069
imp 1070 80
s 639
* 1072 1056
s 1073
= 7 1074
imp 1075 80
all 1076
imp 1077 80
* 1 1074
+ 1079 5
= 865 1080
imp 1081 80
all 1082
imp 1083 80
imp 1084 80
imp 1078 1085
imp 1086 80
imp 1087 425
imp 1088 80
imp 1089 80
imp 1071 1090
imp 1091 80
imp 1092 80
all 1093
imp 1094 80
imp 1095 80
all 1096
imp 1097 80
imp 1098 820
imp 1099 80
imp 1100 80
imp 1055 1101
imp 1102 80
imp 1103 80
all 1104
imp 1105 80
imp 1106 80
all 1107
imp 1108 80
imp 988 1109
all 1110
all 1111
all 1112
all 1113
all 1114
= 126 17
imp 1116 80
= 18 103
imp 1117 1118
= 25 103
imp 106 1120
imp 1121 95
imp 1119 1122
all 1123
all 1124
all 1125
all 1126
* 217 639
s 1128
= 160 1129
imp 1130 80
all 1131
imp 1132 80
* 1 1129
+ 1134 17
= 1056 1135
imp 1136 80
all 1137
imp 1138 80
imp 1139 80
imp 1133 1140
imp 1141 80
* 623 639
s 1143
= 7 1144
imp 1145 80
all 1146
imp 1147 80
* 1 1144
+ 1149 5
= 1056 1150
imp 1151 80
all 1152
imp 1153 80
imp 1154 80
imp 1148 1155
imp 1156 80
+ 5 103
= 1158 1
imp 1159 80
+ 1 103
= 1161 5
imp 1160 1162
imp 1163 80
imp 1157 1164
imp 1165 80
imp 1166 80
imp 1142 1167
imp 1168 80
imp 1169 80
all 1170
imp 1171 80
imp 1172 80
all 1173
imp 1174 80
imp 1157 425
imp 1176 80
imp 1177 80
imp 1142 1178
imp 1179 80
imp 1180 80
all 1181
imp 1182 80
imp 1183 80
all 1184
imp 1185 80
imp 1186 95
imp 1175 1187
all 1188
all 1189
all 1190
all 1191
all 1192
all 1193
= 215 367
imp 1195 80
all 1196
imp 1197 80
+ 372 118
= 17 1199
imp 1200 80
all 1201
imp 1202 80
imp 1203 80
imp 1198 1204
imp 1205 80
imp 385 804
all 1207
imp 1208 80
imp 1206 1209
imp 1210 80
imp 1211 80
imp 348 1212
imp 1213 80
imp 1214 80
all 1215
imp 1216 80
imp 1217 80
all 1218
imp 1219 80
imp 380 1209
imp 1221 80
imp 1222 80
imp 348 1223
imp 1224 80
imp 1225 80
all 1226
imp 1227 80
imp 1228 80
all 1229
imp 1230 80
imp 1231 95
imp 1220 1232
all 1233
all 1234
all 1235
all 1236
all 1237
all 1238
+ 51 1
= 1240 17
imp 1241 80
all 1242
imp 1243 80
= 1240 5
imp 1245 80
all 1246
imp 1247 80
= 1240 66
imp 1249 80
all 1250
imp 1251 80
imp 1248 1252
imp 1244 1253
all 1254
all 1255
imp 183 838
imp 840 1257
all 1258
all 1259
s 222
= 349 1261
imp 1262 80
all 1263
imp 1264 80
* 1 1261
+ 1266 103
= 17 1267
imp 1268 80
all 1269
imp 1270 80
imp 1271 80
imp 1265 1272
imp 1273 80
= 7 216
imp 1275 80
all 1276
imp 1277 80
imp 1278 608
all 1279
imp 1280 80
imp 1274 1281
imp 1282 80
imp 1283 80
imp 348 1284
imp 1285 80
imp 1286 80
all 1287
imp 1288 80
imp 1289 80
all 1290
imp 1291 80
= 7 103
imp 1293 80
all 1294
imp 1295 80
* 237 5
s 1297
= 1240 1298
imp 1299 80
all 1300
imp 1301 80
* 1 1298
+ 1303 0
= 17 1304
imp 1305 80
all 1306
imp 1307 80
imp 1308 80
imp 1302 1309
imp 1310 80
= 7 118
imp 1312 80
all 1313
imp 1314 80
s 1056
* 1316 766
s 1317
= 7 1318
imp 1319 80
all 1320
imp 1321 80
* 1 1318
+ 1323 5
= 749 1324
imp 1325 80
all 1326
imp 1327 80
imp 1328 80
imp 1322 1329
imp 1330 80
imp 1331 425
imp 1332 80
imp 1333 80
imp 937 1334
imp 1335 80
imp 1336 80
all 1337
imp 1338 80
imp 1339 80
all 1340
imp 1341 80
imp 1342 455
imp 1343 80
imp 1344 80
imp 312 1345
imp 1346 80
imp 1347 80
all 1348
imp 1349 80
imp 1350 80
all 1351
imp 1352 80
imp 1315 1353
all 1354
imp 1355 80
imp 1311 1356
imp 1357 80
imp 1358 80
imp 348 1359
imp 1360 80
imp 1361 80
all 1362
imp 1363 80
imp 1364 80
all 1365
imp 1366 80
imp 1367 80
imp 1296 1368
all 1369
imp 183 1370
imp 1370 183
imp 1372 80
imp 1371 1373
imp 1374 80
imp 1292 1375
all 1376
all 1377
all 1378
all 1379
imp 1278 974
all 1381
imp 1382 80
imp 1274 1383
imp 1384 80
imp 1385 80
imp 348 1386
imp 1387 80
imp 1388 80
all 1389
imp 1390 80
imp 1391 80
all 1392
imp 1393 80
* 237 639
s 1395
= 160 1396
imp 1397 80
all 1398
imp 1399 80
* 1 1396
+ 1401 17
= 1056 1402
imp 1403 80
all 1404
imp 1405 80
imp 1406 80
imp 1400 1407
imp 1408 80
+ 5 0
= 1410 1
imp 1411 80
+ 1 0
= 1413 5
imp 1412 1414
imp 1415 80
imp 1157 1416
imp 1417 80
imp 1418 80
imp 1409 1419
imp 1420 80
imp 1421 80
all 1422
imp 1423 80
imp 1424 80
all 1425
imp 1426 80
imp 1427 80
imp 1296 1428
all 1429
imp 183 1430
imp 1430 183
imp 1432 80
imp 1431 1433
imp 1434 80
imp 1394 1435
all 1436
all 1437
all 1438
all 1439
all 1440
* 217 537
s 1442
= 160 1443
imp 1444 80
all 1445
imp 1446 80
* 1 1443
+ 1448 17
= 644 1449
imp 1450 80
all 1451
imp 1452 80
imp 1453 80
imp 1447 1454
imp 1455 80
* 404 537
s 1457
= 7 1458
imp 1459 80
all 1460
imp 1461 80
* 1 1458
+ 1463 5
= 644 1464
imp 1465 80
all 1466
imp 1467 80
imp 1468 80
imp 1462 1469
imp 1470 80
imp 1471 425
imp 1472 80
imp 1473 80
imp 1456 1474
imp 1475 80
imp 1476 80
all 1477
imp 1478 80
imp 1479 80
all 1480
imp 1481 80
imp 1482 455
imp 1483 80
imp 1484 80
imp 312 1485
imp 1486 80
imp 1487 80
all 1488
imp 1489 80
imp 1490 80
all 1491
imp 1492 80
imp 385 1493
all 1494
imp 1495 80
imp 380 1496
imp 1497 80
imp 1498 80
imp 348 1499
imp 1500 80
imp 1501 80
all 1502
imp 1503 80
imp 1504 80
all 1505
imp 1506 80
imp 1507 455
imp 1508 80
imp 1509 80
imp 312 1510
imp 1511 80
imp 1512 80
all 1513
imp 1514 80
imp 1515 80
all 1516
imp 1517 80
imp 385 1518
all 1519
imp 1520 80
imp 380 1521
imp 1522 80
imp 1523 80
imp 348 1524
imp 1525 80
imp 1526 80
all 1527
imp 1528 80
imp 1529 80
all 1530
imp 1531 80
* 1316 749
s 1533
= 7 1534
imp 1535 80
all 1536
imp 1537 80
* 1 1534
+ 1539 5
= 756 1540
imp 1541 80
all 1542
imp 1543 80
imp 1544 80
imp 1538 1545
imp 1546 80
imp 1547 425
imp 1548 80
imp 1549 80
imp 765 1550
imp 1551 80
imp 1552 80
all 1553
imp 1554 80
imp 1555 80
all 1556
imp 1557 80
imp 1558 455
imp 1559 80
imp 1560 80
imp 312 1561
imp 1562 80
imp 1563 80
all 1564
imp 1565 80
imp 1566 80
all 1567
imp 1568 80
imp 1315 1569
all 1570
imp 1571 80
imp 1311 1572
imp 1573 80
imp 1574 80
imp 348 1575
imp 1576 80
imp 1577 80
all 1578
imp 1579 80
imp 1580 80
all 1581
imp 1582 80
imp 1583 80
imp 1315 1584
all 1585
imp 183 1586
imp 1586 183
imp 1588 80
imp 1587 1589
imp 1590 80
imp 1532 1591
imp 1278 722
all 1593
imp 1594 80
imp 1274 1595
imp 1596 80
imp 1597 80
imp 348 1598
imp 1599 80
imp 1600 80
all 1601
imp 1602 80
imp 1603 80
all 1604
imp 1605 80
* 1316 756
s 1607
= 7 1608
imp 1609 80
all 1610
imp 1611 80
* 1 1608
+ 1613 5
= 386 1614
imp 1615 80
all 1616
imp 1617 80
imp 1618 80
imp 1612 1619
imp 1620 80
imp 1621 425
imp 1622 80
imp 1623 80
imp 1003 1624
imp 1625 80
imp 1626 80
all 1627
imp 1628 80
imp 1629 80
all 1630
imp 1631 80
imp 1632 455
imp 1633 80
imp 1634 80
imp 312 1635
imp 1636 80
imp 1637 80
all 1638
imp 1639 80
imp 1640 80
all 1641
imp 1642 80
imp 1315 1643
all 1644
imp 1645 80
imp 1311 1646
imp 1647 80
imp 1648 80
imp 348 1649
imp 1650 80
imp 1651 80
all 1652
imp 1653 80
imp 1654 80
all 1655
imp 1656 80
imp 1657 80
imp 1296 1658
all 1659
imp 183 1660
imp 1660 183
imp 1662 80
imp 1661 1663
imp 1664 80
imp 1606 1665
all 1666
v n19
= 1668 539
imp 1669 80
all 1670
imp 1671 80
imp 1672 80
imp 536 1673
imp 1674 80
= 1668 554
imp 1676 80
all 1677
imp 1678 80
imp 1679 80
imp 552 1680
imp 1681 80
imp 1682 425
imp 1683 80
imp 1684 80
imp 1675 1685
imp 1686 80
imp 1687 80
all 1688
imp 1689 80
imp 1690 80
all 1691
imp 1692 80
imp 1693 455
imp 1694 80
imp 1695 80
imp 312 1696
imp 1697 80
imp 1698 80
all 1699
imp 1700 80
imp 1701 80
all 1702
imp 1703 80
imp 385 1704
all 1705
imp 1706 80
imp 380 1707
imp 1708 80
imp 1709 80
imp 348 1710
imp 1711 80
imp 1712 80
all 1713
imp 1714 80
imp 1715 80
all 1716
imp 1717 80
imp 1718 455
imp 1719 80
imp 1720 80
imp 312 1721
imp 1722 80
imp 1723 80
all 1724
imp 1725 80
imp 1726 80
all 1727
imp 1728 80
imp 1278 1729
all 1730
imp 1731 80
imp 1274 1732
imp 1733 80
imp 1734 80
imp 348 1735
imp 1736 80
imp 1737 80
all 1738
imp 1739 80
imp 1740 80
all 1741
imp 1742 80
= 393 930
imp 1744 80
all 1745
imp 1746 80
imp 1747 80
imp 928 1748
imp 1749 80
= 393 1324
imp 1751 80
all 1752
imp 1753 80
imp 1754 80
imp 1322 1755
imp 1756 80
imp 1757 425
imp 1758 80
imp 1759 80
imp 1750 1760
imp 1761 80
imp 1762 80
all 1763
imp 1764 80
imp 1765 80
all 1766
imp 1767 80
imp 1768 455
imp 1769 80
imp 1770 80
imp 312 1771
imp 1772 80
imp 1773 80
all 1774
imp 1775 80
imp 1776 80
all 1777
imp 1778 80
imp 1315 1779
all 1780
imp 1781 80
imp 1311 1782
imp 1783 80
imp 1784 80
imp 348 1785
imp 1786 80
imp 1787 80
all 1788
imp 1789 80
imp 1790 80
all 1791
imp 1792 80
imp 1793 80
imp 1296 1794
all 1795
imp 183 1796
imp 1796 183
imp 1798 80
imp 1797 1799
imp 1800 80
imp 1743 1801
all 1802
all 1803
hyp
spec 1379 103 1805
spec 1804 17 1806
spec 1667 5 1807
spec 1592 1 1808
mp 1292 1809 1805
mp 1372 1805 1805
intro 1811
intro 1812
mp 1374 1810 1813
intro 1814
dne 1815
= 0 0
* 214 639
s 1818
= 7 1819
imp 1820 80
all 1821
imp 1822 80
* 1 1819
+ 1824 5
= 1056 1825
imp 1826 80
all 1827
imp 1828 80
imp 1829 80
imp 1823 1830
imp 1831 80
imp 1832 1416
imp 1833 80
imp 1834 80
imp 1409 1835
imp 1836 80
imp 1837 80
all 1838
imp 1839 80
imp 1840 80
all 1841
imp 1842 80
imp 1843 80
imp 210 1844
all 1845
imp 1817 80
imp 1847 1846
imp 1846 1847
imp 1849 80
imp 1848 1850
* 866 749
s 1852
= 7 1853
imp 1854 80
all 1855
imp 1856 80
* 1 1853
+ 1858 5
= 756 1859
imp 1860 80
all 1861
imp 1862 80
imp 1863 80
imp 1857 1864
imp 1865 80
imp 1866 425
imp 1867 80
imp 1868 80
imp 765 1869
imp 1870 80
imp 1871 80
all 1872
imp 1873 80
imp 1874 80
all 1875
imp 1876 80
imp 1877 455
imp 1878 80
imp 1879 80
imp 312 1880
imp 1881 80
imp 1882 80
all 1883
imp 1884 80
imp 1885 80
all 1886
imp 1887 80
imp 1278 1888
all 1889
imp 1890 80
imp 1274 1891
imp 1892 80
imp 1893 80
imp 348 1894
imp 1895 80
imp 1896 80
all 1897
imp 1898 80
imp 1899 80
all 1900
imp 1901 80
* 237 1056
s 1903
= 160 1904
imp 1905 80
all 1906
imp 1907 80
* 1 1904
+ 1909 17
= 865 1910
imp 1911 80
all 1912
imp 1913 80
imp 1914 80
imp 1908 1915
imp 1916 80
* 217 1056
s 1918
= 7 1919
imp 1920 80
all 1921
imp 1922 80
* 1 1919
+ 1924 5
= 865 1925
imp 1926 80
all 1927
imp 1928 80
imp 1929 80
imp 1923 1930
imp 1931 80
imp 1932 1416
imp 1933 80
imp 1934 80
imp 1917 1935
imp 1936 80
imp 1937 80
all 1938
imp 1939 80
imp 1940 80
all 1941
imp 1942 80
imp 1943 80
imp 1296 1944
all 1945
imp 183 1946
imp 1946 183
imp 1948 80
imp 1947 1949
imp 1950 80
imp 1902 1951
* 404 756
s 1953
= 7 1954
imp 1955 80
all 1956
imp 1957 80
* 1 1954
+ 1959 5
= 386 1960
imp 1961 80
all 1962
imp 1963 80
imp 1964 80
imp 1958 1965
imp 1966 80
imp 1967 425
imp 1968 80
imp 1969 80
imp 1003 1970
imp 1971 80
imp 1972 80
all 1973
imp 1974 80
imp 1975 80
all 1976
imp 1977 80
imp 1978 455
imp 1979 80
imp 1980 80
imp 312 1981
imp 1982 80
imp 1983 80
all 1984
imp 1985 80
imp 1986 80
all 1987
imp 1988 80
imp 1278 1989
all 1990
imp 1991 80
imp 1274 1992
imp 1993 80
imp 1994 80
imp 348 1995
imp 1996 80
imp 1997 80
all 1998
imp 1999 80
imp 2000 80
all 2001
imp 2002 80
* 237 865
s 2004
= 160 2005
imp 2006 80
all 2007
imp 2008 80
* 1 2005
+ 2010 17
= 403 2011
imp 2012 80
all 2013
imp 2014 80
imp 2015 80
imp 2009 2016
imp 2017 80
* 623 865
s 2019
= 7 2020
imp 2021 80
all 2022
imp 2023 80
* 1 2020
+ 2025 5
= 403 2026
imp 2027 80
all 2028
imp 2029 80
imp 2030 80
imp 2024 2031
imp 2032 80
imp 2033 1416
imp 2034 80
imp 2035 80
imp 2018 2036
imp 2037 80
imp 2038 80
all 2039
imp 2040 80
imp 2041 80
all 2042
imp 2043 80
imp 2044 80
imp 1296 2045
all 2046
imp 183 2047
imp 2047 183
imp 2049 80
imp 2048 2050
imp 2051 80
imp 2003 2052
all 2053
imp 1278 466
all 2055
imp 2056 80
imp 1274 2057
imp 2058 80
imp 2059 80
imp 348 2060
imp 2061 80
imp 2062 80
all 2063
imp 2064 80
imp 2065 80
all 2066
imp 2067 80
* 237 403
s 2069
= 160 2070
imp 2071 80
all 2072
imp 2073 80
* 1 2070
+ 2075 17
= 766 2076
imp 2077 80
all 2078
imp 2079 80
imp 2080 80
imp 2074 2081
imp 2082 80
* 623 403
s 2084
= 7 2085
imp 2086 80
all 2087
imp 2088 80
* 1 2085
+ 2090 5
= 766 2091
imp 2092 80
all 2093
imp 2094 80
imp 2095 80
imp 2089 2096
imp 2097 80
imp 2098 1416
imp 2099 80
imp 2100 80
imp 2083 2101
imp 2102 80
imp 2103 80
all 2104
imp 2105 80
imp 2106 80
all 2107
imp 2108 80
imp 2109 80
imp 1296 2110
all 2111
imp 183 2112
imp 2112 183
imp 2114 80
imp 2113 2115
imp 2116 80
imp 2068 2117
all 2118
all 2119
= 537 930
imp 2121 80
all 2122
imp 2123 80
imp 2124 80
imp 928 2125
imp 2126 80
= 537 945
imp 2128 80
all 2129
imp 2130 80
imp 2131 80
imp 943 2132
imp 2133 80
imp 2134 425
imp 2135 80
imp 2136 80
imp 2127 2137
imp 2138 80
imp 2139 80
all 2140
imp 2141 80
imp 2142 80
all 2143
imp 2144 80
imp 2145 455
imp 2146 80
imp 2147 80
imp 312 2148
imp 2149 80
imp 2150 80
all 2151
imp 2152 80
imp 2153 80
all 2154
imp 2155 80
imp 1278 2156
all 2157
imp 2158 80
imp 1274 2159
imp 2160 80
imp 2161 80
imp 348 2162
imp 2163 80
imp 2164 80
all 2165
imp 2166 80
imp 2167 80
all 2168
imp 2169 80
= 749 1402
imp 2171 80
all 2172
imp 2173 80
imp 2174 80
imp 1400 2175
imp 2176 80
= 749 1150
imp 2178 80
all 2179
imp 2180 80
imp 2181 80
imp 1148 2182
imp 2183 80
imp 2184 1416
imp 2185 80
imp 2186 80
imp 2177 2187
imp 2188 80
imp 2189 80
all 2190
imp 2191 80
imp 2192 80
all 2193
imp 2194 80
imp 2195 80
imp 1296 2196
all 2197
imp 183 2198
imp 2198 183
imp 2200 80
imp 2199 2201
imp 2202 80
imp 2170 2203
all 2204
all 2205
all 2206
spec 1440 118 1805
spec 2207 103 2208
spec 2120 1 2209
spec 2054 1 2210
spec 1952 0 2211
mp 1367 2212 1805
mp 1849 1805 1805
intro 2214
intro 2215
mp 1851 2213 2216
intro 2217
dne 2218
= 160 118
imp 2220 80
all 2221
imp 2222 80
* 214 1056
s 2224
= 160 2225
imp 2226 80
all 2227
imp 2228 80
* 1 2225
+ 2230 17
= 865 2231
imp 2232 80
all 2233
imp 2234 80
imp 2235 80
imp 2229 2236
imp 2237 80
= 7 1904
imp 2239 80
all 2240
imp 2241 80
+ 1909 5
= 865 2243
imp 2244 80
all 2245
imp 2246 80
imp 2247 80
imp 2242 2248
imp 2249 80
imp 2250 1416
imp 2251 80
imp 2252 80
imp 2238 2253
imp 2254 80
imp 2255 80
all 2256
imp 2257 80
imp 2258 80
all 2259
imp 2260 80
imp 2261 80
imp 1278 2262
imp 177 2263
* 214 865
s 2265
= 160 2266
imp 2267 80
all 2268
imp 2269 80
* 1 2266
+ 2271 17
= 403 2272
imp 2273 80
all 2274
imp 2275 80
imp 2276 80
imp 2270 2277
imp 2278 80
= 7 2005
imp 2280 80
all 2281
imp 2282 80
+ 2010 5
= 403 2284
imp 2285 80
all 2286
imp 2287 80
imp 2288 80
imp 2283 2289
imp 2290 80
imp 2291 1416
imp 2292 80
imp 2293 80
imp 2279 2294
imp 2295 80
imp 2296 80
all 2297
imp 2298 80
imp 2299 80
all 2300
imp 2301 80
imp 2302 80
imp 385 2303
imp 177 2304
all 2305
spec 2306 1 1805
spec 2264 5 2307
mp 210 2308 1805
mp 2223 2309 1805
intro 2310
gen 2311
mp 1846 2219 2312
refl 0
law 2314
mp 1817 2313 2315
intro 2316
intro 2317
gen 2318
mp 1370 1816 2319
intro 2320
intro 2321
gen 2322
gen 2323
gen 2324
gen 2325
intro 2326
imp 254 1428
all 2328
imp 183 2329
imp 2329 183
imp 2331 80
imp 2330 2332
imp 2333 80
imp 988 2334
all 2335
imp 1437 2336
all 2337
* 237 381
s 2339
= 160 2340
imp 2341 80
all 2342
imp 2343 80
* 1 2340
+ 2345 17
= 639 2346
imp 2347 80
all 2348
imp 2349 80
imp 2350 80
imp 2344 2351
imp 2352 80
* 217 381
s 2354
= 7 2355
imp 2356 80
all 2357
imp 2358 80
* 1 2355
+ 2360 5
= 639 2361
imp 2362 80
all 2363
imp 2364 80
imp 2365 80
imp 2359 2366
imp 2367 80
imp 2368 1416
imp 2369 80
imp 2370 80
imp 2353 2371
imp 2372 80
imp 2373 80
all 2374
imp 2375 80
imp 2376 80
all 2377
imp 2378 80
imp 2379 80
imp 365 2380
all 2381
imp 183 2382
imp 2382 183
imp 2384 80
imp 2383 2385
imp 2386 80
imp 917 2387
all 2388
ind 1437
spec 172 1 1805
= 160 0
imp 2392 80
all 2393
imp 2394 80
imp 88 177
imp 2395 2396
= 349 17
imp 2398 80
all 2399
imp 2400 80
= 349 5
imp 2402 80
all 2403
imp 2404 80
imp 99 2405
imp 2401 2406
all 2407
spec 116 184 1805
spec 2408 0 2409
spec 2397 1 2410
mp 365 2411 1805
spec 88 1 1805
mp 88 2412 2413
mp 171 2391 2414
intro 2415
dne 2416
intro 2417
gen 2418
intro 2419
mp 2383 1805 2420
= 1 5
imp 365 974
all 2423
imp 2424 80
imp 361 2425
imp 2426 80
imp 2427 80
imp 348 2428
imp 2429 80
imp 2430 80
all 2431
imp 2432 80
imp 2433 80
all 2434
imp 2435 80
imp 2436 506
imp 365 1888
all 2438
imp 2439 80
imp 361 2440
imp 2441 80
imp 2442 80
imp 348 2443
imp 2444 80
imp 2445 80
all 2446
imp 2447 80
imp 2448 80
all 2449
imp 2450 80
imp 2451 506
all 2452
= 386 857
imp 2454 80
all 2455
imp 2456 80
imp 2457 80
imp 855 2458
imp 2459 80
= 386 874
imp 2461 80
all 2462
imp 2463 80
imp 2464 80
imp 872 2465
imp 2466 80
imp 2467 425
imp 2468 80
imp 2469 80
imp 2460 2470
imp 2471 80
imp 2472 80
all 2473
imp 2474 80
imp 2475 80
all 2476
imp 2477 80
imp 2478 455
imp 2479 80
imp 2480 80
imp 312 2481
imp 2482 80
imp 2483 80
all 2484
imp 2485 80
imp 2486 80
all 2487
imp 2488 80
imp 365 2489
all 2490
imp 2491 80
imp 361 2492
imp 2493 80
imp 2494 80
imp 348 2495
imp 2496 80
imp 2497 80
all 2498
imp 2499 80
imp 2500 80
all 2501
imp 2502 80
imp 2503 506
all 2504
all 2505
spec 921 103 1805
spec 2506 17 2507
spec 2453 5 2508
spec 2437 1 2509
mp 917 2510 1805
refl 1
law 2512
subst 2422 1 51 2511 2513
nz 0
law 2515
subst 183 51 1 2514 2516
intro 2517
mp 2384 2421 2518
intro 2519
intro 2520
gen 2521
mp 2389 2390 2522
s 217
* 2524 5
s 2525
= 349 2526
imp 2527 80
all 2528
imp 2529 80
* 1 2526
+ 2531 103
= 17 2532
imp 2533 80
all 2534
imp 2535 80
imp 2536 80
imp 2530 2537
imp 2538 80
= 7 623
imp 2540 80
all 2541
imp 2542 80
imp 2543 804
all 2544
imp 2545 80
imp 2539 2546
imp 2547 80
imp 2548 80
imp 348 2549
imp 2550 80
imp 2551 80
all 2552
imp 2553 80
imp 2554 80
all 2555
imp 2556 80
* 1072 5
s 2558
= 215 2559
imp 2560 80
all 2561
imp 2562 80
* 1 2559
+ 2564 118
= 17 2565
imp 2566 80
all 2567
imp 2568 80
imp 2569 80
imp 2563 2570
imp 2571 80
= 7 1056
imp 2573 80
all 2574
imp 2575 80
s 756
* 2577 386
s 2578
= 7 2579
imp 2580 80
all 2581
imp 2582 80
* 1 2579
+ 2584 5
= 393 2585
imp 2586 80
all 2587
imp 2588 80
imp 2589 80
imp 2583 2590
imp 2591 80
imp 2592 425
imp 2593 80
imp 2594 80
imp 402 2595
imp 2596 80
imp 2597 80
all 2598
imp 2599 80
imp 2600 80
all 2601
imp 2602 80
imp 2603 455
imp 2604 80
imp 2605 80
imp 312 2606
imp 2607 80
imp 2608 80
all 2609
imp 2610 80
imp 2611 80
all 2612
imp 2613 80
imp 2576 2614
all 2615
imp 2616 80
imp 2572 2617
imp 2618 80
imp 2619 80
imp 348 2620
imp 2621 80
imp 2622 80
all 2623
imp 2624 80
imp 2625 80
all 2626
imp 2627 80
* 1072 865
s 2629
= 160 2630
imp 2631 80
all 2632
imp 2633 80
* 1 2630
+ 2635 17
= 403 2636
imp 2637 80
all 2638
imp 2639 80
imp 2640 80
imp 2634 2641
imp 2642 80
* 1316 865
s 2644
= 7 2645
imp 2646 80
all 2647
imp 2648 80
* 1 2645
+ 2650 5
= 403 2651
imp 2652 80
all 2653
imp 2654 80
imp 2655 80
imp 2649 2656
imp 2657 80
imp 2658 425
imp 2659 80
imp 2660 80
imp 2643 2661
imp 2662 80
imp 2663 80
all 2664
imp 2665 80
imp 2666 80
all 2667
imp 2668 80
imp 2669 820
imp 2670 80
imp 2671 80
imp 2628 2672
imp 2673 80
imp 2674 80
all 2675
imp 2676 80
imp 2677 80
all 2678
imp 2679 80
imp 2557 2680
imp 530 1041
all 2682
imp 2683 80
imp 526 2684
imp 2685 80
imp 2686 80
imp 348 2687
imp 2688 80
imp 2689 80
all 2690
imp 2691 80
imp 2692 80
all 2693
imp 2694 80
s 386
* 2696 393
s 2697
= 7 2698
imp 2699 80
all 2700
imp 2701 80
* 1 2698
+ 2703 5
= 537 2704
imp 2705 80
all 2706
imp 2707 80
imp 2708 80
imp 2702 2709
imp 2710 80
imp 2711 425
imp 2712 80
imp 2713 80
imp 546 2714
imp 2715 80
imp 2716 80
all 2717
imp 2718 80
imp 2719 80
all 2720
imp 2721 80
imp 2722 455
imp 2723 80
imp 2724 80
imp 312 2725
imp 2726 80
imp 2727 80
all 2728
imp 2729 80
imp 2730 80
all 2731
imp 2732 80
imp 643 2733
all 2734
imp 2735 80
imp 638 2736
imp 2737 80
imp 2738 80
imp 348 2739
imp 2740 80
imp 2741 80
all 2742
imp 2743 80
imp 2744 80
all 2745
imp 2746 80
= 160 2085
imp 2748 80
all 2749
imp 2750 80
+ 2090 17
= 766 2752
imp 2753 80
all 2754
imp 2755 80
imp 2756 80
imp 2751 2757
imp 2758 80
imp 2759 884
imp 2760 80
imp 2761 80
all 2762
imp 2763 80
imp 2764 80
all 2765
imp 2766 80
imp 2767 820
imp 2768 80
imp 2769 80
imp 2747 2770
imp 2771 80
imp 2772 80
all 2773
imp 2774 80
imp 2775 80
all 2776
imp 2777 80
imp 2695 2778
all 2779
imp 530 466
all 2781
imp 2782 80
imp 526 2783
imp 2784 80
imp 2785 80
imp 348 2786
imp 2787 80
imp 2788 80
all 2789
imp 2790 80
imp 2791 80
all 2792
imp 2793 80
* 1004 537
s 2795
= 7 2796
imp 2797 80
all 2798
imp 2799 80
* 1 2796
+ 2801 5
= 644 2802
imp 2803 80
all 2804
imp 2805 80
imp 2806 80
imp 2800 2807
imp 2808 80
imp 2809 425
imp 2810 80
imp 2811 80
imp 1456 2812
imp 2813 80
imp 2814 80
all 2815
imp 2816 80
imp 2817 80
all 2818
imp 2819 80
imp 2820 455
imp 2821 80
imp 2822 80
imp 312 2823
imp 2824 80
imp 2825 80
all 2826
imp 2827 80
imp 2828 80
all 2829
imp 2830 80
imp 643 2831
all 2832
imp 2833 80
imp 638 2834
imp 2835 80
imp 2836 80
imp 348 2837
imp 2838 80
imp 2839 80
all 2840
imp 2841 80
imp 2842 80
all 2843
imp 2844 80
* 623 766
s 2846
= 160 2847
imp 2848 80
all 2849
imp 2850 80
* 1 2847
+ 2852 17
= 749 2853
imp 2854 80
all 2855
imp 2856 80
imp 2857 80
imp 2851 2858
imp 2859 80
* 1072 766
s 2861
= 7 2862
imp 2863 80
all 2864
imp 2865 80
* 1 2862
+ 2867 5
= 749 2868
imp 2869 80
all 2870
imp 2871 80
imp 2872 80
imp 2866 2873
imp 2874 80
imp 2875 425
imp 2876 80
imp 2877 80
imp 2860 2878
imp 2879 80
imp 2880 80
all 2881
imp 2882 80
imp 2883 80
all 2884
imp 2885 80
imp 2886 820
imp 2887 80
imp 2888 80
imp 2845 2889
imp 2890 80
imp 2891 80
all 2892
imp 2893 80
imp 2894 80
all 2895
imp 2896 80
imp 2794 2897
all 2898
all 2899
imp 530 2156
all 2901
imp 2902 80
imp 526 2903
imp 2904 80
imp 2905 80
imp 348 2906
imp 2907 80
imp 2908 80
all 2909
imp 2910 80
imp 2911 80
all 2912
imp 2913 80
= 651 996
imp 2915 80
all 2916
imp 2917 80
imp 2918 80
imp 994 2919
imp 2920 80
= 651 1012
imp 2922 80
all 2923
imp 2924 80
imp 2925 80
imp 1010 2926
imp 2927 80
imp 2928 425
imp 2929 80
imp 2930 80
imp 2921 2931
imp 2932 80
imp 2933 80
all 2934
imp 2935 80
imp 2936 80
all 2937
imp 2938 80
imp 2939 455
imp 2940 80
imp 2941 80
imp 312 2942
imp 2943 80
imp 2944 80
all 2945
imp 2946 80
imp 2947 80
all 2948
imp 2949 80
imp 643 2950
all 2951
imp 2952 80
imp 638 2953
imp 2954 80
imp 2955 80
imp 348 2956
imp 2957 80
imp 2958 80
all 2959
imp 2960 80
imp 2961 80
all 2962
imp 2963 80
= 756 1064
imp 2965 80
all 2966
imp 2967 80
imp 2968 80
imp 1062 2969
imp 2970 80
= 756 1080
imp 2972 80
all 2973
imp 2974 80
imp 2975 80
imp 1078 2976
imp 2977 80
imp 2978 425
imp 2979 80
imp 2980 80
imp 2971 2981
imp 2982 80
imp 2983 80
all 2984
imp 2985 80
imp 2986 80
all 2987
imp 2988 80
imp 2989 820
imp 2990 80
imp 2991 80
imp 2964 2992
imp 2993 80
imp 2994 80
all 2995
imp 2996 80
imp 2997 80
all 2998
imp 2999 80
imp 2914 3000
all 3001
all 3002
all 3003
spec 1114 118 1805
spec 3004 103 3005
spec 2900 17 3006
spec 2780 5 3007
spec 2681 1 3008
mp 988 3009 1805
= 7 214
imp 3011 80
all 3012
imp 3013 80
imp 1087 1416
imp 3015 80
imp 3016 80
imp 1917 3017
imp 3018 80
imp 3019 80
all 3020
imp 3021 80
imp 3022 80
all 3023
imp 3024 80
imp 3025 80
imp 3014 3026
all 3027
imp 840 3028
imp 3028 840
imp 3030 80
imp 3029 3031
imp 3032 80
= 17 0
imp 3034 80
imp 2658 1416
imp 3036 80
imp 3037 80
imp 2018 3038
imp 3039 80
imp 3040 80
all 3041
imp 3042 80
imp 3043 80
all 3044
imp 3045 80
imp 3046 80
imp 530 3047
all 3048
imp 3035 3049
imp 3049 3035
imp 3051 80
imp 3050 3052
imp 3053 80
= 1 118
imp 3055 80
imp 881 1416
imp 3057 80
imp 3058 80
imp 2083 3059
imp 3060 80
imp 3061 80
all 3062
imp 3063 80
imp 3064 80
all 3065
imp 3066 80
imp 3067 80
imp 385 3068
all 3069
imp 3035 3070
imp 3070 3035
imp 3072 80
imp 3071 3073
+ 217 1
= 3075 2559
imp 3076 80
all 3077
imp 3078 80
+ 2564 216
= 17 3080
imp 3081 80
all 3082
imp 3083 80
imp 3084 80
imp 3079 3085
imp 3086 80
imp 3087 2617
imp 3088 80
imp 3089 80
imp 348 3090
imp 3091 80
imp 3092 80
all 3093
imp 3094 80
imp 3095 80
all 3096
imp 3097 80
* 1316 5
s 3099
= 349 3100
imp 3101 80
all 3102
imp 3103 80
* 1 3100
+ 3105 103
= 17 3106
imp 3107 80
all 3108
imp 3109 80
imp 3110 80
imp 3104 3111
imp 3112 80
= 7 865
imp 3114 80
all 3115
imp 3116 80
imp 3117 2733
all 3118
imp 3119 80
imp 3113 3120
imp 3121 80
imp 3122 80
imp 348 3123
imp 3124 80
imp 3125 80
all 3126
imp 3127 80
imp 3128 80
all 3129
imp 3130 80
* 237 766
s 3132
= 160 3133
imp 3134 80
all 3135
imp 3136 80
* 1 3133
+ 3138 17
= 749 3139
imp 3140 80
all 3141
imp 3142 80
imp 3143 80
imp 3137 3144
imp 3145 80
imp 952 1416
imp 3147 80
imp 3148 80
imp 3146 3149
imp 3150 80
imp 3151 80
all 3152
imp 3153 80
imp 3154 80
all 3155
imp 3156 80
imp 3157 80
imp 643 3158
all 3159
imp 183 3160
imp 3160 183
imp 3162 80
imp 3161 3163
imp 3164 80
imp 3131 3165
spec 3166 17 1805
mp 3098 3167 1805
mp 3071 1805 1805
intro 3169
intro 3170
mp 3074 3168 3171
intro 3172
dne 3173
= 66 0
imp 3175 80
* 103 1
= 3177 0
imp 3178 80
= 103 0
imp 3180 80
imp 3179 3181
spec 842 17 1805
spec 3182 5 3183
subst 183 103 66 1805 1805
mp 3176 3184 3185
mp 3035 3174 3186
spec 3069 1 3187
= 8 216
imp 3189 80
all 3190
imp 3191 80
spec 201 1 1805
spec 200 118 3193
spec 845 1 1805
spec 844 118 3195
mp 530 3196 1805
mp 3192 3194 3197
mp 3056 3198 1805
mp 1278 3188 3199
mp 3047 1805 3200
intro 3201
imp 3179 183
spec 848 17 1805
spec 3203 5 3204
mp 3176 3205 3185
imp 2643 3038
imp 3207 80
imp 3208 80
all 3209
imp 3210 80
imp 3211 80
all 3212
imp 3213 80
imp 2658 1164
imp 3215 80
imp 3216 80
imp 2643 3217
imp 3218 80
imp 3219 80
all 3220
imp 3221 80
imp 3222 80
all 3223
imp 3224 80
* 1316 403
s 3226
= 160 3227
imp 3228 80
all 3229
imp 3230 80
* 1 3227
+ 3232 17
= 766 3233
imp 3234 80
all 3235
imp 3236 80
imp 3237 80
imp 3231 3238
imp 3239 80
+ 5 118
= 3241 1
imp 3242 80
+ 1 118
= 3244 5
imp 3243 3245
imp 3246 80
imp 881 3247
imp 3248 80
imp 3249 80
imp 3240 3250
imp 3251 80
imp 3252 80
all 3253
imp 3254 80
imp 3255 80
all 3256
imp 3257 80
imp 3240 884
imp 3259 80
imp 3260 80
all 3261
imp 3262 80
imp 3263 80
all 3264
imp 3265 80
= 17 1
imp 3266 3267
imp 3258 3268
* 866 766
s 3270
= 160 3271
imp 3272 80
all 3273
imp 3274 80
* 1 3271
+ 3276 17
= 749 3277
imp 3278 80
all 3279
imp 3280 80
imp 3281 80
imp 3275 3282
imp 3283 80
imp 952 1164
imp 3285 80
imp 3286 80
imp 3284 3287
imp 3288 80
imp 3289 80
all 3290
imp 3291 80
imp 3292 80
all 3293
imp 3294 80
imp 3284 955
imp 3296 80
imp 3297 80
all 3298
imp 3299 80
imp 3300 80
all 3301
imp 3302 80
imp 3303 95
imp 3295 3304
all 3305
imp 782 1164
imp 3307 80
imp 3308 80
imp 765 3309
imp 3310 80
imp 3311 80
all 3312
imp 3313 80
imp 3314 80
all 3315
imp 3316 80
imp 793 95
imp 3317 3318
all 3319
all 3320
* 623 756
s 3322
= 7 3323
imp 3324 80
all 3325
imp 3326 80
* 1 3323
+ 3328 5
= 386 3329
imp 3330 80
all 3331
imp 3332 80
imp 3333 80
imp 3327 3334
imp 3335 80
imp 3336 1164
imp 3337 80
imp 3338 80
imp 1003 3339
imp 3340 80
imp 3341 80
all 3342
imp 3343 80
imp 3344 80
all 3345
imp 3346 80
imp 3336 425
imp 3348 80
imp 3349 80
imp 1003 3350
imp 3351 80
imp 3352 80
all 3353
imp 3354 80
imp 3355 80
all 3356
imp 3357 80
imp 3358 95
imp 3347 3359
all 3360
all 3361
all 3362
= 393 1135
imp 3364 80
all 3365
imp 3366 80
imp 3367 80
imp 1133 3368
imp 3369 80
= 393 1150
imp 3371 80
all 3372
imp 3373 80
imp 3374 80
imp 1148 3375
imp 3376 80
imp 3377 1164
imp 3378 80
imp 3379 80
imp 3370 3380
imp 3381 80
imp 3382 80
all 3383
imp 3384 80
imp 3385 80
all 3386
imp 3387 80
imp 3377 425
imp 3389 80
imp 3390 80
imp 3370 3391
imp 3392 80
imp 3393 80
all 3394
imp 3395 80
imp 3396 80
all 3397
imp 3398 80
imp 3399 95
imp 3388 3400
all 3401
all 3402
all 3403
all 3404
spec 1193 639 1805
spec 3405 381 3406
spec 3363 216 3407
spec 3321 118 3408
spec 3306 5 3409
spec 3269 0 3410
mp 3225 3411 1805
mp 3214 3412 1805
intro 3413
subst 3067 1 118 1805 1805
mp 3214 3414 3415
mp 839 3206 3416
intro 3417
mp 3047 1805 3418
intro 3419
mp 3056 3202 3420
intro 3421
dne 3422
intro 3423
gen 3424
intro 3425
mp 3050 1805 3426
= 1 103
refl 17
law 3429
subst 3428 17 56 1805 3430
= 67 0
imp 3432 80
imp 183 3433
imp 3035 3434
spec 1259 5 1805
spec 3435 1 3436
imp 1278 3047
all 3438
imp 840 3439
imp 3439 840
imp 3441 80
imp 3440 3442
= 349 2559
imp 3444 80
all 3445
imp 3446 80
+ 2564 103
= 17 3448
imp 3449 80
all 3450
imp 3451 80
imp 3452 80
imp 3447 3453
imp 3454 80
imp 3455 2617
imp 3456 80
imp 3457 80
imp 348 3458
imp 3459 80
imp 3460 80
all 3461
imp 3462 80
imp 3463 80
all 3464
imp 3465 80
imp 183 3070
imp 3070 183
imp 3468 80
imp 3467 3469
imp 3470 80
imp 3466 3471
spec 3472 5 1805
mp 1055 3473 1805
mp 3441 1805 1805
intro 3475
intro 3476
mp 3443 3474 3477
intro 3478
dne 3479
imp 2543 3068
spec 3481 1 1805
+ 216 1
= 3483 217
imp 3484 80
all 3485
imp 3486 80
= 160 381
imp 3488 80
all 3489
imp 3490 80
+ 381 1
= 3492 5
imp 3493 80
all 3494
imp 3495 80
imp 3496 177
imp 3491 3497
spec 2408 118 2409
spec 3498 214 3499
mp 1278 3500 1805
spec 93 118 1805
mp 3487 3501 3502
mp 530 3482 3503
intro 3504
gen 3505
mp 3439 3480 3506
mp 840 3437 3507
imp 1071 3017
imp 3509 80
imp 3510 80
all 3511
imp 3512 80
imp 3513 80
all 3514
imp 3515 80
= 215 214
imp 3517 80
all 3518
imp 3519 80
spec 3048 103 1805
spec 83 237 1805
mp 3520 3521 3522
subst 2669 1 0 1805 1805
mp 3516 3523 3524
intro 3525
mp 183 3508 3526
subst 183 56 17 3431 3527
intro 3528
mp 3051 3427 3529
intro 3530
intro 3531
mp 819 1805 1805
intro 3533
intro 3534
mp 1099 1805 3535
intro 3536
dne 3537
mp 819 3532 3538
intro 3539
mp 1098 1805 1805
intro 3541
intro 3542
mp 1099 1805 3543
intro 3544
dne 3545
mp 1098 3540 3546
intro 3547
mp 1100 1805 1805
intro 3549
intro 3550
mp 1102 1805 3551
intro 3552
dne 3553
mp 1100 3548 3554
intro 3555
mp 1055 1805 1805
intro 3557
intro 3558
mp 1102 1805 3559
intro 3560
dne 3561
mp 1055 3556 3562
intro 3563
mp 1103 3564 1805
mp 3054 1805 3565
intro 3566
gen 3567
mp 1105 1805 3568
intro 3569
dne 3570
mp 3033 1805 3571
intro 3572
gen 3573
mp 1108 3010 3574
intro 3575
dne 3576
intro 3577
gen 3578
intro 3579
gen 3580
mp 2338 2523 3581
gen 3582
gen 3583
gen 3584
mp 1441 2327 3585
intro 3586
imp 254 1368
all 3588
imp 183 3589
imp 3589 183
imp 3591 80
imp 3590 3592
imp 3593 80
imp 622 3594
all 3595
imp 1377 3596
all 3597
= 7 3227
imp 3599 80
all 3600
imp 3601 80
+ 3232 5
= 766 3603
imp 3604 80
all 3605
imp 3606 80
imp 3607 80
imp 3602 3608
imp 3609 80
imp 3610 425
imp 3611 80
imp 3612 80
imp 864 3613
imp 3614 80
imp 3615 80
all 3616
imp 3617 80
imp 3618 80
all 3619
imp 3620 80
imp 3621 455
imp 3622 80
imp 3623 80
imp 312 3624
imp 3625 80
imp 3626 80
all 3627
imp 3628 80
imp 3629 80
all 3630
imp 3631 80
imp 1315 3632
all 3633
imp 3634 80
imp 1311 3635
imp 3636 80
imp 3637 80
imp 348 3638
imp 3639 80
imp 3640 80
all 3641
imp 3642 80
imp 3643 80
all 3644
imp 3645 80
imp 3646 80
imp 365 3647
all 3648
imp 183 3649
imp 3649 183
imp 3651 80
imp 3650 3652
imp 3653 80
imp 505 3654
all 3655
ind 1377
mp 3650 1805 2420
imp 365 608
all 3659
imp 3660 80
imp 361 3661
imp 3662 80
imp 3663 80
imp 348 3664
imp 3665 80
imp 3666 80
all 3667
imp 3668 80
imp 3669 80
all 3670
imp 3671 80
imp 3672 506
= 644 395
imp 3674 80
all 3675
imp 3676 80
imp 3677 80
imp 392 3678
imp 3679 80
= 644 412
imp 3681 80
all 3682
imp 3683 80
imp 3684 80
imp 410 3685
imp 3686 80
imp 3687 425
imp 3688 80
imp 3689 80
imp 3680 3690
imp 3691 80
imp 3692 80
all 3693
imp 3694 80
imp 3695 80
all 3696
imp 3697 80
imp 3698 455
imp 3699 80
imp 3700 80
imp 312 3701
imp 3702 80
imp 3703 80
all 3704
imp 3705 80
imp 3706 80
all 3707
imp 3708 80
imp 385 3709
all 3710
imp 3711 80
imp 380 3712
imp 3713 80
imp 3714 80
imp 348 3715
imp 3716 80
imp 3717 80
all 3718
imp 3719 80
imp 3720 80
all 3721
imp 3722 80
imp 3723 455
imp 3724 80
imp 3725 80
imp 312 3726
imp 3727 80
imp 3728 80
all 3729
imp 3730 80
imp 3731 80
all 3732
imp 3733 80
imp 365 3734
all 3735
imp 3736 80
imp 361 3737
imp 3738 80
imp 3739 80
imp 348 3740
imp 3741 80
imp 3742 80
all 3743
imp 3744 80
imp 3745 80
all 3746
imp 3747 80
imp 3748 506
all 3749
spec 509 17 1805
spec 3750 5 3751
spec 3673 1 3752
mp 505 3753 1805
subst 2422 1 51 3754 2513
subst 183 51 1 3755 2516
intro 3756
mp 3651 3658 3757
intro 3758
intro 3759
gen 3760
mp 3656 3657 3761
imp 2543 1518
all 3763
imp 3764 80
imp 2539 3765
imp 3766 80
imp 3767 80
imp 348 3768
imp 3769 80
imp 3770 80
all 3771
imp 3772 80
imp 3773 80
all 3774
imp 3775 80
* 217 651
s 3777
= 160 3778
imp 3779 80
all 3780
imp 3781 80
* 1 3778
+ 3783 17
= 1668 3784
imp 3785 80
all 3786
imp 3787 80
imp 3788 80
imp 3782 3789
imp 3790 80
* 404 651
s 3792
= 7 3793
imp 3794 80
all 3795
imp 3796 80
* 1 3793
+ 3798 5
= 1668 3799
imp 3800 80
all 3801
imp 3802 80
imp 3803 80
imp 3797 3804
imp 3805 80
imp 3806 425
imp 3807 80
imp 3808 80
imp 3791 3809
imp 3810 80
imp 3811 80
all 3812
imp 3813 80
imp 3814 80
all 3815
imp 3816 80
imp 3817 455
imp 3818 80
imp 3819 80
imp 312 3820
imp 3821 80
imp 3822 80
all 3823
imp 3824 80
imp 3825 80
all 3826
imp 3827 80
imp 385 3828
all 3829
imp 3830 80
imp 380 3831
imp 3832 80
imp 3833 80
imp 348 3834
imp 3835 80
imp 3836 80
all 3837
imp 3838 80
imp 3839 80
all 3840
imp 3841 80
imp 3842 455
imp 3843 80
imp 3844 80
imp 312 3845
imp 3846 80
imp 3847 80
all 3848
imp 3849 80
imp 3850 80
all 3851
imp 3852 80
imp 2576 3853
all 3854
imp 3855 80
imp 2572 3856
imp 3857 80
imp 3858 80
imp 348 3859
imp 3860 80
imp 3861 80
all 3862
imp 3863 80
imp 3864 80
all 3865
imp 3866 80
imp 2576 1041
all 3868
imp 3869 80
imp 3455 3870
imp 3871 80
imp 3872 80
imp 348 3873
imp 3874 80
imp 3875 80
all 3876
imp 3877 80
imp 3878 80
all 3879
imp 3880 80
imp 3881 820
imp 3882 80
imp 3883 80
imp 3867 3884
imp 3885 80
imp 3886 80
all 3887
imp 3888 80
imp 3889 80
all 3890
imp 3891 80
imp 3776 3892
imp 530 722
all 3894
imp 3895 80
imp 526 3896
imp 3897 80
imp 3898 80
imp 348 3899
imp 3900 80
imp 3901 80
all 3902
imp 3903 80
imp 3904 80
all 3905
imp 3906 80
* 217 1668
s 3908
= 160 3909
imp 3910 80
all 3911
imp 3912 80
v n20
* 1 3909
+ 3915 17
= 3914 3916
imp 3917 80
all 3918
imp 3919 80
imp 3920 80
imp 3913 3921
imp 3922 80
* 404 1668
s 3924
= 7 3925
imp 3926 80
all 3927
imp 3928 80
* 1 3925
+ 3930 5
= 3914 3931
imp 3932 80
all 3933
imp 3934 80
imp 3935 80
imp 3929 3936
imp 3937 80
imp 3938 425
imp 3939 80
imp 3940 80
imp 3923 3941
imp 3942 80
imp 3943 80
all 3944
imp 3945 80
imp 3946 80
all 3947
imp 3948 80
imp 3949 455
imp 3950 80
imp 3951 80
imp 312 3952
imp 3953 80
imp 3954 80
all 3955
imp 3956 80
imp 3957 80
all 3958
imp 3959 80
imp 385 3960
all 3961
imp 3962 80
imp 380 3963
imp 3964 80
imp 3965 80
imp 348 3966
imp 3967 80
imp 3968 80
all 3969
imp 3970 80
imp 3971 80
all 3972
imp 3973 80
imp 3974 455
imp 3975 80
imp 3976 80
imp 312 3977
imp 3978 80
imp 3979 80
all 3980
imp 3981 80
imp 3982 80
all 3983
imp 3984 80
imp 643 3985
all 3986
imp 3987 80
imp 638 3988
imp 3989 80
imp 3990 80
imp 348 3991
imp 3992 80
imp 3993 80
all 3994
imp 3995 80
imp 3996 80
all 3997
imp 3998 80
* 767 386
s 4000
= 7 4001
imp 4002 80
all 4003
imp 4004 80
* 1 4001
+ 4006 5
= 393 4007
imp 4008 80
all 4009
imp 4010 80
imp 4011 80
imp 4005 4012
imp 4013 80
imp 4014 425
imp 4015 80
imp 4016 80
imp 402 4017
imp 4018 80
imp 4019 80
all 4020
imp 4021 80
imp 4022 80
all 4023
imp 4024 80
imp 4025 455
imp 4026 80
imp 4027 80
imp 312 4028
imp 4029 80
imp 4030 80
all 4031
imp 4032 80
imp 4033 80
all 4034
imp 4035 80
imp 643 4036
all 4037
imp 4038 80
imp 748 4039
imp 4040 80
imp 4041 80
imp 348 4042
imp 4043 80
imp 4044 80
all 4045
imp 4046 80
imp 4047 80
all 4048
imp 4049 80
imp 4050 820
imp 4051 80
imp 4052 80
imp 3999 4053
imp 4054 80
imp 4055 80
all 4056
imp 4057 80
imp 4058 80
all 4059
imp 4060 80
imp 3907 4061
all 4062
imp 530 1729
all 4064
imp 4065 80
imp 526 4066
imp 4067 80
imp 4068 80
imp 348 4069
imp 4070 80
imp 4071 80
all 4072
imp 4073 80
imp 4074 80
all 4075
imp 4076 80
v n21
= 4078 653
imp 4079 80
all 4080
imp 4081 80
imp 4082 80
imp 650 4083
imp 4084 80
= 4078 668
imp 4086 80
all 4087
imp 4088 80
imp 4089 80
imp 666 4090
imp 4091 80
imp 4092 425
imp 4093 80
imp 4094 80
imp 4085 4095
imp 4096 80
imp 4097 80
all 4098
imp 4099 80
imp 4100 80
all 4101
imp 4102 80
imp 4103 455
imp 4104 80
imp 4105 80
imp 312 4106
imp 4107 80
imp 4108 80
all 4109
imp 4110 80
imp 4111 80
all 4112
imp 4113 80
imp 385 4114
all 4115
imp 4116 80
imp 380 4117
imp 4118 80
imp 4119 80
imp 348 4120
imp 4121 80
imp 4122 80
all 4123
imp 4124 80
imp 4125 80
all 4126
imp 4127 80
imp 4128 455
imp 4129 80
imp 4130 80
imp 312 4131
imp 4132 80
imp 4133 80
all 4134
imp 4135 80
imp 4136 80
all 4137
imp 4138 80
imp 643 4139
all 4140
imp 4141 80
imp 638 4142
imp 4143 80
imp 4144 80
imp 348 4145
imp 4146 80
imp 4147 80
all 4148
imp 4149 80
imp 4150 80
all 4151
imp 4152 80
= 537 758
imp 4154 80
all 4155
imp 4156 80
imp 4157 80
imp 755 4158
imp 4159 80
= 537 775
imp 4161 80
all 4162
imp 4163 80
imp 4164 80
imp 773 4165
imp 4166 80
imp 4167 425
imp 4168 80
imp 4169 80
imp 4160 4170
imp 4171 80
imp 4172 80
all 4173
imp 4174 80
imp 4175 80
all 4176
imp 4177 80
imp 4178 455
imp 4179 80
imp 4180 80
imp 312 4181
imp 4182 80
imp 4183 80
all 4184
imp 4185 80
imp 4186 80
all 4187
imp 4188 80
imp 643 4189
all 4190
imp 4191 80
imp 748 4192
imp 4193 80
imp 4194 80
imp 348 4195
imp 4196 80
imp 4197 80
all 4198
imp 4199 80
imp 4200 80
all 4201
imp 4202 80
imp 4203 820
imp 4204 80
imp 4205 80
imp 4153 4206
imp 4207 80
imp 4208 80
all 4209
imp 4210 80
imp 4211 80
all 4212
imp 4213 80
imp 4077 4214
all 4215
all 4216
spec 835 103 1805
spec 4217 17 4218
spec 4063 5 4219
spec 3893 1 4220
mp 622 4221 1805
imp 3014 1584
all 4223
imp 840 4224
imp 4224 840
imp 4226 80
imp 4225 4227
imp 4228 80
imp 530 1658
all 4230
imp 3035 4231
imp 4231 3035
imp 4233 80
imp 4232 4234
imp 4235 80
* 1316 386
s 4237
= 7 4238
imp 4239 80
all 4240
imp 4241 80
* 1 4238
+ 4243 5
= 393 4244
imp 4245 80
all 4246
imp 4247 80
imp 4248 80
imp 4242 4249
imp 4250 80
imp 4251 425
imp 4252 80
imp 4253 80
imp 402 4254
imp 4255 80
imp 4256 80
all 4257
imp 4258 80
imp 4259 80
all 4260
imp 4261 80
imp 4262 455
imp 4263 80
imp 4264 80
imp 312 4265
imp 4266 80
imp 4267 80
all 4268
imp 4269 80
imp 4270 80
all 4271
imp 4272 80
imp 1315 4273
all 4274
imp 4275 80
imp 1311 4276
imp 4277 80
imp 4278 80
imp 348 4279
imp 4280 80
imp 4281 80
all 4282
imp 4283 80
imp 4284 80
all 4285
imp 4286 80
imp 4287 80
imp 385 4288
all 4289
imp 3035 4290
imp 4290 3035
imp 4292 80
imp 4291 4293
imp 3087 3856
imp 4295 80
imp 4296 80
imp 348 4297
imp 4298 80
imp 4299 80
all 4300
imp 4301 80
imp 4302 80
all 4303
imp 4304 80
imp 3117 3985
all 4306
imp 4307 80
imp 3113 4308
imp 4309 80
imp 4310 80
imp 348 4311
imp 4312 80
imp 4313 80
all 4314
imp 4315 80
imp 4316 80
all 4317
imp 4318 80
* 1316 393
s 4320
= 7 4321
imp 4322 80
all 4323
imp 4324 80
* 1 4321
+ 4326 5
= 537 4327
imp 4328 80
all 4329
imp 4330 80
imp 4331 80
imp 4325 4332
imp 4333 80
imp 4334 425
imp 4335 80
imp 4336 80
imp 546 4337
imp 4338 80
imp 4339 80
all 4340
imp 4341 80
imp 4342 80
all 4343
imp 4344 80
imp 4345 455
imp 4346 80
imp 4347 80
imp 312 4348
imp 4349 80
imp 4350 80
all 4351
imp 4352 80
imp 4353 80
all 4354
imp 4355 80
imp 1315 4356
all 4357
imp 4358 80
imp 1311 4359
imp 4360 80
imp 4361 80
imp 348 4362
imp 4363 80
imp 4364 80
all 4365
imp 4366 80
imp 4367 80
all 4368
imp 4369 80
imp 4370 80
imp 643 4371
all 4372
imp 183 4373
imp 4373 183
imp 4375 80
imp 4374 4376
imp 4377 80
imp 4319 4378
spec 4379 17 1805
mp 4305 4380 1805
mp 4291 1805 1805
intro 4382
intro 4383
mp 4294 4381 4384
intro 4385
dne 4386
mp 3035 4387 3186
spec 4289 1 4388
mp 1278 4389 3199
mp 1658 1805 4390
intro 4391
= 1240 2559
imp 4393 80
all 4394
imp 4395 80
+ 2564 0
= 17 4397
imp 4398 80
all 4399
imp 4400 80
imp 4401 80
imp 4396 4402
imp 4403 80
imp 4404 3870
imp 4405 80
imp 4406 80
imp 348 4407
imp 4408 80
imp 4409 80
all 4410
imp 4411 80
imp 4412 80
all 4413
imp 4414 80
imp 2572 3870
imp 4416 80
imp 4417 80
imp 348 4418
imp 4419 80
imp 4420 80
all 4421
imp 4422 80
imp 4423 80
all 4424
imp 4425 80
= 3075 3100
imp 4427 80
all 4428
imp 4429 80
+ 3105 216
= 17 4431
imp 4432 80
all 4433
imp 4434 80
imp 4435 80
imp 4430 4436
imp 4437 80
imp 3117 2614
all 4439
imp 4440 80
imp 4438 4441
imp 4442 80
imp 4443 80
imp 348 4444
imp 4445 80
imp 4446 80
all 4447
imp 4448 80
imp 4449 80
all 4450
imp 4451 80
imp 3113 4441
imp 4453 80
imp 4454 80
imp 348 4455
imp 4456 80
imp 4457 80
all 4458
imp 4459 80
imp 4460 80
all 4461
imp 4462 80
imp 4463 3267
imp 4452 4464
* 866 5
s 4466
= 215 4467
imp 4468 80
all 4469
imp 4470 80
* 1 4467
+ 4472 118
= 17 4473
imp 4474 80
all 4475
imp 4476 80
imp 4477 80
imp 4471 4478
imp 4479 80
= 7 403
imp 4481 80
all 4482
imp 4483 80
imp 4484 2733
all 4485
imp 4486 80
imp 4480 4487
imp 4488 80
imp 4489 80
imp 348 4490
imp 4491 80
imp 4492 80
all 4493
imp 4494 80
imp 4495 80
all 4496
imp 4497 80
= 349 4467
imp 4499 80
all 4500
imp 4501 80
+ 4472 103
= 17 4503
imp 4504 80
all 4505
imp 4506 80
imp 4507 80
imp 4502 4508
imp 4509 80
imp 4510 4487
imp 4511 80
imp 4512 80
imp 348 4513
imp 4514 80
imp 4515 80
all 4516
imp 4517 80
imp 4518 80
all 4519
imp 4520 80
imp 4521 95
imp 4498 4522
all 4523
s 393
* 4525 537
s 4526
= 7 4527
imp 4528 80
all 4529
imp 4530 80
* 1 4527
+ 4532 5
= 644 4533
imp 4534 80
all 4535
imp 4536 80
imp 4537 80
imp 4531 4538
imp 4539 80
imp 4540 425
imp 4541 80
imp 4542 80
imp 1456 4543
imp 4544 80
imp 4545 80
all 4546
imp 4547 80
imp 4548 80
all 4549
imp 4550 80
imp 4551 455
imp 4552 80
imp 4553 80
imp 312 4554
imp 4555 80
imp 4556 80
all 4557
imp 4558 80
imp 4559 80
all 4560
imp 4561 80
imp 385 4562
all 4563
imp 4564 80
imp 1206 4565
imp 4566 80
imp 4567 80
imp 348 4568
imp 4569 80
imp 4570 80
all 4571
imp 4572 80
imp 4573 80
all 4574
imp 4575 80
imp 380 4565
imp 4577 80
imp 4578 80
imp 348 4579
imp 4580 80
imp 4581 80
all 4582
imp 4583 80
imp 4584 80
all 4585
imp 4586 80
imp 4587 95
imp 4576 4588
all 4589
all 4590
* 767 644
s 4592
= 7 4593
imp 4594 80
all 4595
imp 4596 80
* 1 4593
+ 4598 5
= 651 4599
imp 4600 80
all 4601
imp 4602 80
imp 4603 80
imp 4597 4604
imp 4605 80
imp 4606 425
imp 4607 80
imp 4608 80
imp 660 4609
imp 4610 80
imp 4611 80
all 4612
imp 4613 80
imp 4614 80
all 4615
imp 4616 80
imp 4617 455
imp 4618 80
imp 4619 80
imp 312 4620
imp 4621 80
imp 4622 80
all 4623
imp 4624 80
imp 4625 80
all 4626
imp 4627 80
imp 385 4628
all 4629
imp 4630 80
imp 1206 4631
imp 4632 80
imp 4633 80
imp 348 4634
imp 4635 80
imp 4636 80
all 4637
imp 4638 80
imp 4639 80
all 4640
imp 4641 80
imp 380 4631
imp 4643 80
imp 4644 80
imp 348 4645
imp 4646 80
imp 4647 80
all 4648
imp 4649 80
imp 4650 80
all 4651
imp 4652 80
imp 4653 95
imp 4642 4654
all 4655
all 4656
all 4657
= 1668 758
imp 4659 80
all 4660
imp 4661 80
imp 4662 80
imp 755 4663
imp 4664 80
= 1668 775
imp 4666 80
all 4667
imp 4668 80
imp 4669 80
imp 773 4670
imp 4671 80
imp 4672 425
imp 4673 80
imp 4674 80
imp 4665 4675
imp 4676 80
imp 4677 80
all 4678
imp 4679 80
imp 4680 80
all 4681
imp 4682 80
imp 4683 455
imp 4684 80
imp 4685 80
imp 312 4686
imp 4687 80
imp 4688 80
all 4689
imp 4690 80
imp 4691 80
all 4692
imp 4693 80
imp 385 4694
all 4695
imp 4696 80
imp 1206 4697
imp 4698 80
imp 4699 80
imp 348 4700
imp 4701 80
imp 4702 80
all 4703
imp 4704 80
imp 4705 80
all 4706
imp 4707 80
imp 380 4697
imp 4709 80
imp 4710 80
imp 348 4711
imp 4712 80
imp 4713 80
all 4714
imp 4715 80
imp 4716 80
all 4717
imp 4718 80
imp 4719 95
imp 4708 4720
all 4721
all 4722
all 4723
all 4724
spec 1238 381 1805
spec 4725 216 4726
spec 4658 118 4727
spec 4591 118 4728
spec 4524 5 4729
spec 4465 0 4730
mp 4426 4731 1805
mp 4415 4732 1805
intro 4733
subst 4287 1 118 1805 1805
mp 4415 4734 4735
mp 839 3206 4736
intro 4737
mp 1658 1805 4738
intro 4739
mp 3056 4392 4740
intro 4741
dne 4742
intro 4743
gen 4744
intro 4745
mp 4232 1805 4746
imp 1278 1658
all 4748
imp 840 4749
imp 4749 840
imp 4751 80
imp 4750 4752
imp 3455 3856
imp 4754 80
imp 4755 80
imp 348 4756
imp 4757 80
imp 4758 80
all 4759
imp 4760 80
imp 4761 80
all 4762
imp 4763 80
imp 183 4290
imp 4290 183
imp 4766 80
imp 4765 4767
imp 4768 80
imp 4764 4769
spec 4770 5 1805
mp 736 4771 1805
mp 4751 1805 1805
intro 4773
intro 4774
mp 4753 4772 4775
intro 4776
dne 4777
imp 2543 4288
spec 4779 1 1805
mp 530 4780 3503
intro 4781
gen 4782
mp 4749 4778 4783
mp 840 3437 4784
= 1240 625
imp 4786 80
all 4787
imp 4788 80
+ 630 0
= 17 4790
imp 4791 80
all 4792
imp 4793 80
imp 4794 80
imp 4789 4795
imp 4796 80
imp 4797 807
imp 4798 80
imp 4799 80
imp 348 4800
imp 4801 80
imp 4802 80
all 4803
imp 4804 80
imp 4805 80
all 4806
imp 4807 80
spec 4230 103 1805
mp 3520 4809 3522
subst 3881 1 0 1805 1805
mp 4808 4810 4811
intro 4812
mp 183 4785 4813
subst 183 56 17 3431 4814
intro 4815
mp 4233 4747 4816
intro 4817
intro 4818
mp 821 1805 3535
intro 4820
dne 4821
mp 819 4819 4822
intro 4823
mp 818 1805 1805
intro 4825
intro 4826
mp 821 1805 4827
intro 4828
dne 4829
mp 818 4824 4830
intro 4831
mp 822 1805 1805
intro 4833
intro 4834
mp 824 1805 4835
intro 4836
dne 4837
mp 822 4832 4838
intro 4839
mp 736 1805 1805
intro 4841
intro 4842
mp 824 1805 4843
intro 4844
dne 4845
mp 736 4840 4846
intro 4847
mp 825 4848 1805
mp 4236 1805 4849
intro 4850
gen 4851
mp 827 1805 4852
intro 4853
dne 4854
mp 4229 1805 4855
intro 4856
gen 4857
mp 830 4222 4858
intro 4859
dne 4860
intro 4861
gen 4862
intro 4863
gen 4864
mp 3598 3762 4865
gen 4866
gen 4867
mp 1380 3587 4868
intro 4869
= 0 56
= 0 1
imp 4872 80
imp 1248 4873
spec 180 0 1805
spec 4874 56 4875
= 1240 103
imp 4877 80
all 4878
imp 4879 80
= 1240 139
imp 4881 80
all 4882
imp 4883 80
imp 1248 4884
imp 4880 4885
spec 1255 5 1805
spec 4886 1 4887
= 0 5
imp 4889 80
= 2 17
imp 4891 80
all 4892
imp 4893 80
imp 4873 1248
imp 88 4895
spec 201 0 1805
spec 4896 5 4897
spec 88 5 1805
mp 4894 4898 4899
subst 182 0 5 1805 2315
mp 839 1805 4901
intro 4902
mp 4890 4900 4903
mp 1244 4888 4904
spec 4896 1 4897
mp 88 4906 2413
subst 182 0 1 1805 2315
mp 182 1805 4908
intro 4909
mp 4873 4907 4910
mp 1248 4905 4911
mp 1252 4876 4912
= 1 66
refl 56
law 4915
subst 4914 56 0 1805 4916
mp 4871 4913 4917
intro 4918
intro 4919
intro 4920
gen 4921
gen 4922
mp 1260 4870 4923
intro 4924
* 51 51
+ 4926 1
= 4927 66
imp 4928 80
all 4929
imp 4930 80
= 1240 4926
imp 4932 80
all 4933
imp 4934 80
= 4927 5
imp 4936 80
all 4937
imp 4938 80
imp 4939 1248
imp 4935 4940
imp 99 1248
imp 1244 4942
all 4943
spec 116 51 1805
spec 4944 4926 4945
spec 4941 56 4946
= 51 4926
= 51 1
imp 4949 1248
spec 101 51 1805
spec 4950 4926 4951
= 1 4926
spec 53 51 1805
refl 4926
law 4955
subst 4953 4926 51 4954 4956
mp 4948 4952 4957
mp 4935 4947 4958
= 4927 139
imp 4960 80
all 4961
imp 4962 80
imp 1248 4963
imp 4880 4964
= 1240 118
imp 4966 80
all 4967
imp 4968 80
* 51 17
+ 4970 1
* 118 5
= 4971 4972
imp 4973 80
all 4974
imp 4975 80
imp 99 4976
imp 4969 4977
all 4978
= 4971 139
imp 4980 80
all 4981
imp 4982 80
imp 99 4983
imp 4880 4984
all 4985
all 4986
spec 148 51 1805
spec 4987 5 4988
spec 4979 51 4989
spec 4965 1 4990
mp 1244 4991 1805
mp 1248 4992 1805
mp 4931 4959 4993
intro 4994
intro 4995
gen 4996
gen 4997
mp 1256 4925 4998
intro 4999
= 215 2526
imp 5001 80
all 5002
imp 5003 80
+ 2531 118
= 17 5005
imp 5006 80
all 5007
imp 5008 80
imp 5009 80
imp 5004 5010
imp 5011 80
imp 5012 2546
imp 5013 80
imp 5014 80
imp 348 5015
imp 5016 80
imp 5017 80
all 5018
imp 5019 80
imp 5020 80
all 5021
imp 5022 80
imp 2557 95
imp 5023 5024
all 5025
all 5026
imp 1235 5027
all 5028
= 215 335
imp 5030 80
all 5031
imp 5032 80
+ 340 118
= 17 5034
imp 5035 80
all 5036
imp 5037 80
imp 5038 80
imp 5033 5039
imp 5040 80
imp 5041 2425
imp 5042 80
imp 5043 80
imp 348 5044
imp 5045 80
imp 5046 80
all 5047
imp 5048 80
imp 5049 80
all 5050
imp 5051 80
imp 2436 95
imp 5052 5053
all 5054
all 5055
ind 1235
imp 365 804
all 5058
imp 5059 80
imp 361 5060
imp 5061 80
imp 5062 80
imp 348 5063
imp 5064 80
imp 5065 80
all 5066
imp 5067 80
imp 5068 80
all 5069
imp 5070 80
imp 5071 506
* 866 756
s 5073
= 7 5074
imp 5075 80
all 5076
imp 5077 80
* 1 5074
+ 5079 5
= 386 5080
imp 5081 80
all 5082
imp 5083 80
imp 5084 80
imp 5078 5085
imp 5086 80
imp 5087 425
imp 5088 80
imp 5089 80
imp 1003 5090
imp 5091 80
imp 5092 80
all 5093
imp 5094 80
imp 5095 80
all 5096
imp 5097 80
imp 5098 455
imp 5099 80
imp 5100 80
imp 312 5101
imp 5102 80
imp 5103 80
all 5104
imp 5105 80
imp 5106 80
all 5107
imp 5108 80
imp 365 5109
all 5110
imp 5111 80
imp 361 5112
imp 5113 80
imp 5114 80
imp 348 5115
imp 5116 80
imp 5117 80
all 5118
imp 5119 80
imp 5120 80
all 5121
imp 5122 80
imp 5123 506
all 5124
= 393 857
imp 5126 80
all 5127
imp 5128 80
imp 5129 80
imp 855 5130
imp 5131 80
= 393 874
imp 5133 80
all 5134
imp 5135 80
imp 5136 80
imp 872 5137
imp 5138 80
imp 5139 425
imp 5140 80
imp 5141 80
imp 5132 5142
imp 5143 80
imp 5144 80
all 5145
imp 5146 80
imp 5147 80
all 5148
imp 5149 80
imp 5150 455
imp 5151 80
imp 5152 80
imp 312 5153
imp 5154 80
imp 5155 80
all 5156
imp 5157 80
imp 5158 80
all 5159
imp 5160 80
imp 365 5161
all 5162
imp 5163 80
imp 361 5164
imp 5165 80
imp 5166 80
imp 348 5167
imp 5168 80
imp 5169 80
all 5170
imp 5171 80
imp 5172 80
all 5173
imp 5174 80
imp 5175 506
all 5176
all 5177
spec 921 118 1805
spec 5178 103 5179
spec 5125 17 5180
spec 5072 1 5181
mp 2436 5182 1805
subst 2422 1 51 5183 2513
spec 5072 5 5181
mp 5052 5185 1805
subst 3267 51 1 5184 5186
intro 5187
intro 5188
gen 5189
gen 5190
mp 5056 5057 5191
= 103 56
imp 5193 80
imp 2669 5194
imp 5195 80
imp 5196 80
imp 2628 5197
imp 5198 80
imp 5199 80
all 5200
imp 5201 80
imp 5202 80
all 5203
s 623
* 5205 5
s 5206
= 349 5207
imp 5208 80
all 5209
imp 5210 80
* 1 5207
+ 5212 103
= 17 5213
imp 5214 80
all 5215
imp 5216 80
imp 5217 80
imp 5211 5218
imp 5219 80
= 7 1072
imp 5221 80
all 5222
imp 5223 80
imp 5224 1041
all 5225
imp 5226 80
imp 5220 5227
imp 5228 80
imp 5229 80
imp 348 5230
imp 5231 80
imp 5232 80
all 5233
imp 5234 80
imp 5235 80
all 5236
imp 5237 80
= 215 3100
imp 5239 80
all 5240
imp 5241 80
+ 3105 118
= 17 5243
imp 5244 80
all 5245
imp 5246 80
imp 5247 80
imp 5242 5248
imp 5249 80
imp 5250 3120
imp 5251 80
imp 5252 80
imp 348 5253
imp 5254 80
imp 5255 80
all 5256
imp 5257 80
imp 5258 80
all 5259
imp 5260 80
imp 3266 820
imp 5262 80
imp 5263 80
imp 5261 5264
imp 5265 80
imp 5266 80
all 5267
imp 5268 80
imp 5269 80
all 5270
imp 5271 80
imp 5238 5272
imp 530 2614
all 5274
imp 5275 80
imp 526 5276
imp 5277 80
imp 5278 80
imp 348 5279
imp 5280 80
imp 5281 80
all 5282
imp 5283 80
imp 5284 80
all 5285
imp 5286 80
imp 643 4562
all 5288
imp 5289 80
imp 638 5290
imp 5291 80
imp 5292 80
imp 348 5293
imp 5294 80
imp 5295 80
all 5296
imp 5297 80
imp 5298 80
all 5299
imp 5300 80
imp 2860 955
imp 5302 80
imp 5303 80
all 5304
imp 5305 80
imp 5306 80
all 5307
imp 5308 80
imp 5309 820
imp 5310 80
imp 5311 80
imp 5301 5312
imp 5313 80
imp 5314 80
all 5315
imp 5316 80
imp 5317 80
all 5318
imp 5319 80
imp 5287 5320
all 5321
imp 530 583
all 5323
imp 5324 80
imp 526 5325
imp 5326 80
imp 5327 80
imp 348 5328
imp 5329 80
imp 5330 80
all 5331
imp 5332 80
imp 5333 80
all 5334
imp 5335 80
* 1004 644
s 5337
= 7 5338
imp 5339 80
all 5340
imp 5341 80
* 1 5338
+ 5343 5
= 651 5344
imp 5345 80
all 5346
imp 5347 80
imp 5348 80
imp 5342 5349
imp 5350 80
imp 5351 425
imp 5352 80
imp 5353 80
imp 660 5354
imp 5355 80
imp 5356 80
all 5357
imp 5358 80
imp 5359 80
all 5360
imp 5361 80
imp 5362 455
imp 5363 80
imp 5364 80
imp 312 5365
imp 5366 80
imp 5367 80
all 5368
imp 5369 80
imp 5370 80
all 5371
imp 5372 80
imp 643 5373
all 5374
imp 5375 80
imp 638 5376
imp 5377 80
imp 5378 80
imp 348 5379
imp 5380 80
imp 5381 80
all 5382
imp 5383 80
imp 5384 80
all 5385
imp 5386 80
* 623 749
s 5388
= 160 5389
imp 5390 80
all 5391
imp 5392 80
* 1 5389
+ 5394 17
= 756 5395
imp 5396 80
all 5397
imp 5398 80
imp 5399 80
imp 5393 5400
imp 5401 80
* 1072 749
s 5403
= 7 5404
imp 5405 80
all 5406
imp 5407 80
* 1 5404
+ 5409 5
= 756 5410
imp 5411 80
all 5412
imp 5413 80
imp 5414 80
imp 5408 5415
imp 5416 80
imp 5417 425
imp 5418 80
imp 5419 80
imp 5402 5420
imp 5421 80
imp 5422 80
all 5423
imp 5424 80
imp 5425 80
all 5426
imp 5427 80
imp 5428 820
imp 5429 80
imp 5430 80
imp 5387 5431
imp 5432 80
imp 5433 80
all 5434
imp 5435 80
imp 5436 80
all 5437
imp 5438 80
imp 5336 5439
all 5440
all 5441
= 644 930
imp 5443 80
all 5444
imp 5445 80
imp 5446 80
imp 928 5447
imp 5448 80
= 644 945
imp 5450 80
all 5451
imp 5452 80
imp 5453 80
imp 943 5454
imp 5455 80
imp 5456 425
imp 5457 80
imp 5458 80
imp 5449 5459
imp 5460 80
imp 5461 80
all 5462
imp 5463 80
imp 5464 80
all 5465
imp 5466 80
imp 5467 455
imp 5468 80
imp 5469 80
imp 312 5470
imp 5471 80
imp 5472 80
all 5473
imp 5474 80
imp 5475 80
all 5476
imp 5477 80
imp 530 5478
all 5479
imp 5480 80
imp 526 5481
imp 5482 80
imp 5483 80
imp 348 5484
imp 5485 80
imp 5486 80
all 5487
imp 5488 80
imp 5489 80
all 5490
imp 5491 80
= 1668 996
imp 5493 80
all 5494
imp 5495 80
imp 5496 80
imp 994 5497
imp 5498 80
= 1668 1012
imp 5500 80
all 5501
imp 5502 80
imp 5503 80
imp 1010 5504
imp 5505 80
imp 5506 425
imp 5507 80
imp 5508 80
imp 5499 5509
imp 5510 80
imp 5511 80
all 5512
imp 5513 80
imp 5514 80
all 5515
imp 5516 80
imp 5517 455
imp 5518 80
imp 5519 80
imp 312 5520
imp 5521 80
imp 5522 80
all 5523
imp 5524 80
imp 5525 80
all 5526
imp 5527 80
imp 643 5528
all 5529
imp 5530 80
imp 638 5531
imp 5532 80
imp 5533 80
imp 348 5534
imp 5535 80
imp 5536 80
all 5537
imp 5538 80
imp 5539 80
all 5540
imp 5541 80
= 386 1064
imp 5543 80
all 5544
imp 5545 80
imp 5546 80
imp 1062 5547
imp 5548 80
= 386 1080
imp 5550 80
all 5551
imp 5552 80
imp 5553 80
imp 1078 5554
imp 5555 80
imp 5556 425
imp 5557 80
imp 5558 80
imp 5549 5559
imp 5560 80
imp 5561 80
all 5562
imp 5563 80
imp 5564 80
all 5565
imp 5566 80
imp 5567 820
imp 5568 80
imp 5569 80
imp 5542 5570
imp 5571 80
imp 5572 80
all 5573
imp 5574 80
imp 5575 80
all 5576
imp 5577 80
imp 5492 5578
all 5579
all 5580
all 5581
spec 1114 216 1805
spec 5582 118 5583
spec 5442 103 5584
spec 5322 17 5585
spec 5273 5 5586
mp 5023 5587 1805
= 103 17
imp 4484 4562
all 5590
imp 5591 80
imp 4480 5592
imp 5593 80
imp 5594 80
imp 348 5595
imp 5596 80
imp 5597 80
all 5598
imp 5599 80
imp 5600 80
all 5601
imp 5602 80
= 118 56
imp 5604 80
imp 3303 5605
imp 5606 80
imp 5607 80
imp 5603 5608
imp 5609 80
imp 5610 80
all 5611
imp 5612 80
imp 5613 80
all 5614
s 1072
* 5616 5
s 5617
= 3075 5618
imp 5619 80
all 5620
imp 5621 80
* 1 5618
+ 5623 216
= 17 5624
imp 5625 80
all 5626
imp 5627 80
imp 5628 80
imp 5622 5629
imp 5630 80
= 7 1316
imp 5632 80
all 5633
imp 5634 80
imp 5635 2614
all 5636
imp 5637 80
imp 5631 5638
imp 5639 80
imp 5640 80
imp 348 5641
imp 5642 80
imp 5643 80
all 5644
imp 5645 80
imp 5646 80
all 5647
imp 5648 80
s 1316
* 5650 5
s 5651
= 349 5652
imp 5653 80
all 5654
imp 5655 80
* 1 5652
+ 5657 103
= 17 5658
imp 5659 80
all 5660
imp 5661 80
imp 5662 80
imp 5656 5663
imp 5664 80
= 7 866
imp 5666 80
all 5667
imp 5668 80
imp 5669 2733
all 5670
imp 5671 80
imp 5665 5672
imp 5673 80
imp 5674 80
imp 348 5675
imp 5676 80
imp 5677 80
all 5678
imp 5679 80
imp 5680 80
all 5681
imp 5682 80
* 404 5
s 5684
= 215 5685
imp 5686 80
all 5687
imp 5688 80
* 1 5685
+ 5690 118
= 17 5691
imp 5692 80
all 5693
imp 5694 80
imp 5695 80
imp 5689 5696
imp 5697 80
= 7 766
imp 5699 80
all 5700
imp 5701 80
s 537
* 5703 644
s 5704
= 7 5705
imp 5706 80
all 5707
imp 5708 80
* 1 5705
+ 5710 5
= 651 5711
imp 5712 80
all 5713
imp 5714 80
imp 5715 80
imp 5709 5716
imp 5717 80
imp 5718 425
imp 5719 80
imp 5720 80
imp 660 5721
imp 5722 80
imp 5723 80
all 5724
imp 5725 80
imp 5726 80
all 5727
imp 5728 80
imp 5729 455
imp 5730 80
imp 5731 80
imp 312 5732
imp 5733 80
imp 5734 80
all 5735
imp 5736 80
imp 5737 80
all 5738
imp 5739 80
imp 5702 5740
all 5741
imp 5742 80
imp 5698 5743
imp 5744 80
imp 5745 80
imp 348 5746
imp 5747 80
imp 5748 80
all 5749
imp 5750 80
imp 5751 80
all 5752
imp 5753 80
* 404 749
s 5755
= 160 5756
imp 5757 80
all 5758
imp 5759 80
* 1 5756
+ 5761 17
= 756 5762
imp 5763 80
all 5764
imp 5765 80
imp 5766 80
imp 5760 5767
imp 5768 80
imp 5769 785
imp 5770 80
imp 5771 80
all 5772
imp 5773 80
imp 5774 80
all 5775
imp 5776 80
imp 5777 820
imp 5778 80
imp 5779 80
imp 5754 5780
imp 5781 80
imp 5782 80
all 5783
imp 5784 80
imp 5785 80
all 5786
imp 5787 80
imp 5683 5788
imp 530 4562
all 5790
imp 5791 80
imp 526 5792
imp 5793 80
imp 5794 80
imp 348 5795
imp 5796 80
imp 5797 80
all 5798
imp 5799 80
imp 5800 80
all 5801
imp 5802 80
s 644
* 5804 651
s 5805
= 7 5806
imp 5807 80
all 5808
imp 5809 80
* 1 5806
+ 5811 5
= 1668 5812
imp 5813 80
all 5814
imp 5815 80
imp 5816 80
imp 5810 5817
imp 5818 80
imp 5819 425
imp 5820 80
imp 5821 80
imp 3791 5822
imp 5823 80
imp 5824 80
all 5825
imp 5826 80
imp 5827 80
all 5828
imp 5829 80
imp 5830 455
imp 5831 80
imp 5832 80
imp 312 5833
imp 5834 80
imp 5835 80
all 5836
imp 5837 80
imp 5838 80
all 5839
imp 5840 80
imp 643 5841
all 5842
imp 5843 80
imp 638 5844
imp 5845 80
imp 5846 80
imp 348 5847
imp 5848 80
imp 5849 80
all 5850
imp 5851 80
imp 5852 80
all 5853
imp 5854 80
= 160 3323
imp 5856 80
all 5857
imp 5858 80
+ 3328 17
= 386 5860
imp 5861 80
all 5862
imp 5863 80
imp 5864 80
imp 5859 5865
imp 5866 80
imp 5867 1022
imp 5868 80
imp 5869 80
all 5870
imp 5871 80
imp 5872 80
all 5873
imp 5874 80
imp 5875 820
imp 5876 80
imp 5877 80
imp 5855 5878
imp 5879 80
imp 5880 80
all 5881
imp 5882 80
imp 5883 80
all 5884
imp 5885 80
imp 5803 5886
all 5887
imp 530 697
all 5889
imp 5890 80
imp 526 5891
imp 5892 80
imp 5893 80
imp 348 5894
imp 5895 80
imp 5896 80
all 5897
imp 5898 80
imp 5899 80
all 5900
imp 5901 80
* 1004 1668
s 5903
= 7 5904
imp 5905 80
all 5906
imp 5907 80
* 1 5904
+ 5909 5
= 3914 5910
imp 5911 80
all 5912
imp 5913 80
imp 5914 80
imp 5908 5915
imp 5916 80
imp 5917 425
imp 5918 80
imp 5919 80
imp 3923 5920
imp 5921 80
imp 5922 80
all 5923
imp 5924 80
imp 5925 80
all 5926
imp 5927 80
imp 5928 455
imp 5929 80
imp 5930 80
imp 312 5931
imp 5932 80
imp 5933 80
all 5934
imp 5935 80
imp 5936 80
all 5937
imp 5938 80
imp 643 5939
all 5940
imp 5941 80
imp 638 5942
imp 5943 80
imp 5944 80
imp 348 5945
imp 5946 80
imp 5947 80
all 5948
imp 5949 80
imp 5950 80
all 5951
imp 5952 80
* 623 386
s 5954
= 160 5955
imp 5956 80
all 5957
imp 5958 80
* 1 5955
+ 5960 17
= 393 5961
imp 5962 80
all 5963
imp 5964 80
imp 5965 80
imp 5959 5966
imp 5967 80
* 1072 386
s 5969
= 7 5970
imp 5971 80
all 5972
imp 5973 80
* 1 5970
+ 5975 5
= 393 5976
imp 5977 80
all 5978
imp 5979 80
imp 5980 80
imp 5974 5981
imp 5982 80
imp 5983 425
imp 5984 80
imp 5985 80
imp 5968 5986
imp 5987 80
imp 5988 80
all 5989
imp 5990 80
imp 5991 80
all 5992
imp 5993 80
imp 5994 820
imp 5995 80
imp 5996 80
imp 5953 5997
imp 5998 80
imp 5999 80
all 6000
imp 6001 80
imp 6002 80
all 6003
imp 6004 80
imp 5902 6005
all 6006
all 6007
= 1668 930
imp 6009 80
all 6010
imp 6011 80
imp 6012 80
imp 928 6013
imp 6014 80
= 1668 945
imp 6016 80
all 6017
imp 6018 80
imp 6019 80
imp 943 6020
imp 6021 80
imp 6022 425
imp 6023 80
imp 6024 80
imp 6015 6025
imp 6026 80
imp 6027 80
all 6028
imp 6029 80
imp 6030 80
all 6031
imp 6032 80
imp 6033 455
imp 6034 80
imp 6035 80
imp 312 6036
imp 6037 80
imp 6038 80
all 6039
imp 6040 80
imp 6041 80
all 6042
imp 6043 80
imp 530 6044
all 6045
imp 6046 80
imp 526 6047
imp 6048 80
imp 6049 80
imp 348 6050
imp 6051 80
imp 6052 80
all 6053
imp 6054 80
imp 6055 80
all 6056
imp 6057 80
= 4078 996
imp 6059 80
all 6060
imp 6061 80
imp 6062 80
imp 994 6063
imp 6064 80
= 4078 1012
imp 6066 80
all 6067
imp 6068 80
imp 6069 80
imp 1010 6070
imp 6071 80
imp 6072 425
imp 6073 80
imp 6074 80
imp 6065 6075
imp 6076 80
imp 6077 80
all 6078
imp 6079 80
imp 6080 80
all 6081
imp 6082 80
imp 6083 455
imp 6084 80
imp 6085 80
imp 312 6086
imp 6087 80
imp 6088 80
all 6089
imp 6090 80
imp 6091 80
all 6092
imp 6093 80
imp 643 6094
all 6095
imp 6096 80
imp 638 6097
imp 6098 80
imp 6099 80
imp 348 6100
imp 6101 80
imp 6102 80
all 6103
imp 6104 80
imp 6105 80
all 6106
imp 6107 80
= 537 1064
imp 6109 80
all 6110
imp 6111 80
imp 6112 80
imp 1062 6113
imp 6114 80
= 537 1080
imp 6116 80
all 6117
imp 6118 80
imp 6119 80
imp 1078 6120
imp 6121 80
imp 6122 425
imp 6123 80
imp 6124 80
imp 6115 6125
imp 6126 80
imp 6127 80
all 6128
imp 6129 80
imp 6130 80
all 6131
imp 6132 80
imp 6133 820
imp 6134 80
imp 6135 80
imp 6108 6136
imp 6137 80
imp 6138 80
all 6139
imp 6140 80
imp 6141 80
all 6142
imp 6143 80
imp 6058 6144
all 6145
all 6146
all 6147
spec 1114 639 1805
spec 6148 381 6149
spec 6008 216 6150
spec 5888 118 6151
spec 5789 17 6152
mp 5649 6153 1805
= 118 103
= 216 118
= 381 1
* 103 17
* 118 103
= 6159 1
= 1 216
refl 118
law 6162
subst 6161 118 56 1805 6163
* 1 103
= 6165 66
+ 623 1
= 6167 4467
imp 6168 80
all 6169
imp 6170 80
+ 4472 381
= 17 6172
imp 6173 80
all 6174
imp 6175 80
imp 6176 80
imp 6171 6177
imp 6178 80
imp 6179 5592
imp 6180 80
imp 6181 80
imp 348 6182
imp 6183 80
imp 6184 80
all 6185
imp 6186 80
imp 6187 80
all 6188
imp 6189 80
+ 1072 1
= 6191 5685
imp 6192 80
all 6193
imp 6194 80
+ 5690 639
= 17 6196
imp 6197 80
all 6198
imp 6199 80
imp 6200 80
imp 6195 6201
imp 6202 80
imp 6203 5743
imp 6204 80
imp 6205 80
imp 348 6206
imp 6207 80
imp 6208 80
all 6209
imp 6210 80
imp 6211 80
all 6212
imp 6213 80
= 349 5685
imp 6215 80
all 6216
imp 6217 80
+ 5690 103
= 17 6219
imp 6220 80
all 6221
imp 6222 80
imp 6223 80
imp 6218 6224
imp 6225 80
imp 6226 5743
imp 6227 80
imp 6228 80
imp 348 6229
imp 6230 80
imp 6231 80
all 6232
imp 6233 80
imp 6234 80
all 6235
imp 6236 80
= 118 1
imp 6237 6238
imp 6214 6239
* 767 5
s 6241
= 215 6242
imp 6243 80
all 6244
imp 6245 80
* 1 6242
+ 6247 118
= 17 6248
imp 6249 80
all 6250
imp 6251 80
imp 6252 80
imp 6246 6253
imp 6254 80
= 7 749
imp 6256 80
all 6257
imp 6258 80
imp 6259 5841
all 6260
imp 6261 80
imp 6255 6262
imp 6263 80
imp 6264 80
imp 348 6265
imp 6266 80
imp 6267 80
all 6268
imp 6269 80
imp 6270 80
all 6271
imp 6272 80
= 349 6242
imp 6274 80
all 6275
imp 6276 80
+ 6247 103
= 17 6278
imp 6279 80
all 6280
imp 6281 80
imp 6282 80
imp 6277 6283
imp 6284 80
imp 6285 6262
imp 6286 80
imp 6287 80
imp 348 6288
imp 6289 80
imp 6290 80
all 6291
imp 6292 80
imp 6293 80
all 6294
imp 6295 80
imp 6296 95
imp 6273 6297
all 6298
spec 6299 103 1805
spec 6240 5 6300
mp 6190 6301 1805
mp 5603 6302 1805
refl 103
law 6304
subst 3055 103 5 6303 6305
= 67 66
imp 952 3247
imp 6308 80
imp 6309 80
imp 3284 6310
imp 6311 80
imp 6312 80
all 6313
imp 6314 80
imp 6315 80
all 6316
imp 6317 80
+ 5 216
= 6319 1
imp 6320 80
+ 1 216
= 6322 5
imp 6321 6323
imp 6324 80
imp 782 6325
imp 6326 80
imp 6327 80
imp 5769 6328
imp 6329 80
imp 6330 80
all 6331
imp 6332 80
imp 6333 80
all 6334
imp 6335 80
= 103 1
imp 5777 6337
imp 6336 6338
* 767 756
s 6340
= 160 6341
imp 6342 80
all 6343
imp 6344 80
* 1 6341
+ 6346 17
= 386 6347
imp 6348 80
all 6349
imp 6350 80
imp 6351 80
imp 6345 6352
imp 6353 80
imp 1019 1164
imp 6355 80
imp 6356 80
imp 6354 6357
imp 6358 80
imp 6359 80
all 6360
imp 6361 80
imp 6362 80
all 6363
imp 6364 80
imp 6354 1022
imp 6366 80
imp 6367 80
all 6368
imp 6369 80
imp 6370 80
all 6371
imp 6372 80
imp 6373 95
imp 6365 6374
all 6375
imp 2592 1164
imp 6377 80
imp 6378 80
imp 402 6379
imp 6380 80
imp 6381 80
all 6382
imp 6383 80
imp 6384 80
all 6385
imp 6386 80
imp 2603 95
imp 6387 6388
all 6389
all 6390
* 623 393
s 6392
= 7 6393
imp 6394 80
all 6395
imp 6396 80
* 1 6393
+ 6398 5
= 537 6399
imp 6400 80
all 6401
imp 6402 80
imp 6403 80
imp 6397 6404
imp 6405 80
imp 6406 1164
imp 6407 80
imp 6408 80
imp 546 6409
imp 6410 80
imp 6411 80
all 6412
imp 6413 80
imp 6414 80
all 6415
imp 6416 80
imp 6406 425
imp 6418 80
imp 6419 80
imp 546 6420
imp 6421 80
imp 6422 80
all 6423
imp 6424 80
imp 6425 80
all 6426
imp 6427 80
imp 6428 95
imp 6417 6429
all 6430
all 6431
all 6432
= 644 1135
imp 6434 80
all 6435
imp 6436 80
imp 6437 80
imp 1133 6438
imp 6439 80
= 644 1150
imp 6441 80
all 6442
imp 6443 80
imp 6444 80
imp 1148 6445
imp 6446 80
imp 6447 1164
imp 6448 80
imp 6449 80
imp 6440 6450
imp 6451 80
imp 6452 80
all 6453
imp 6454 80
imp 6455 80
all 6456
imp 6457 80
imp 6447 425
imp 6459 80
imp 6460 80
imp 6440 6461
imp 6462 80
imp 6463 80
all 6464
imp 6465 80
imp 6466 80
all 6467
imp 6468 80
imp 6469 95
imp 6458 6470
all 6471
all 6472
all 6473
all 6474
spec 1193 865 1805
spec 6475 1056 6476
spec 6433 639 6477
spec 6391 381 6478
spec 6376 17 6479
spec 6339 1 6480
mp 6318 6481 1805
mp 3303 6482 1805
subst 3428 17 1 6483 3430
subst 6307 1 17 6484 4916
subst 6166 5 103 6306 6485
subst 6160 56 118 6164 6486
subst 6157 6158 118 6487 1805
intro 6488
mp 5604 1805 1805
intro 6490
intro 6491
mp 5606 1805 6492
intro 6493
dne 6494
mp 5604 6489 6495
intro 6496
mp 3303 1805 1805
intro 6498
intro 6499
mp 5606 1805 6500
intro 6501
dne 6502
mp 3303 6497 6503
intro 6504
mp 5607 1805 1805
intro 6506
intro 6507
mp 5609 1805 6508
intro 6509
dne 6510
mp 5607 6505 6511
intro 6512
mp 5603 1805 1805
intro 6514
intro 6515
mp 5609 1805 6516
intro 6517
dne 6518
mp 5603 6513 6519
intro 6520
mp 5610 6521 1805
mp 6156 1805 6522
intro 6523
gen 6524
mp 5612 1805 6525
intro 6526
dne 6527
mp 6155 1805 6528
intro 6529
gen 6530
mp 5615 6154 6531
intro 6532
dne 6533
intro 6534
mp 5193 1805 1805
intro 6536
intro 6537
mp 5195 1805 6538
intro 6539
dne 6540
mp 5193 6535 6541
intro 6542
mp 2669 1805 1805
intro 6544
intro 6545
mp 5195 1805 6546
intro 6547
dne 6548
mp 2669 6543 6549
intro 6550
mp 5196 1805 1805
intro 6552
intro 6553
mp 5198 1805 6554
intro 6555
dne 6556
mp 5196 6551 6557
intro 6558
mp 2628 1805 1805
intro 6560
intro 6561
mp 5198 1805 6562
intro 6563
dne 6564
mp 2628 6559 6565
intro 6566
mp 5199 6567 1805
mp 5589 1805 6568
intro 6569
gen 6570
mp 5201 1805 6571
intro 6572
dne 6573
mp 37 1805 6574
intro 6575
gen 6576
mp 5204 5588 6577
intro 6578
dne 6579
intro 6580
intro 6581
gen 6582
gen 6583
intro 6584
gen 6585
mp 5029 5192 6586
gen 6587
gen 6588
gen 6589
mp 1239 5000 6590
intro 6591
imp 2658 3247
imp 6593 80
imp 6594 80
imp 2643 6595
imp 6596 80
imp 6597 80
all 6598
imp 6599 80
imp 6600 80
all 6601
+ 103 118
= 6603 17
imp 6604 80
+ 17 118
= 6606 103
imp 6605 6607
+ 103 216
= 6609 17
imp 6610 80
+ 17 216
= 6612 103
imp 6611 6613
+ 118 381
= 6615 103
imp 6616 80
+ 103 381
= 6618 118
imp 6617 6619
= 104 118
imp 121 6621
imp 6622 6157
imp 6620 6623
+ 216 5
= 6625 118
imp 6626 80
+ 118 5
= 6628 216
imp 6627 6629
= 3483 118
imp 6631 80
= 119 216
imp 6632 6633
imp 6634 95
imp 6630 6635
all 6636
+ 381 5
= 6638 17
imp 6639 80
= 18 381
imp 6640 6641
= 3492 17
imp 6643 80
= 25 381
imp 6644 6645
imp 6646 95
imp 6642 6647
all 6648
all 6649
spec 1126 103 1805
spec 6650 17 6651
spec 6637 216 6652
spec 6624 118 6653
mp 6614 6654 1805
+ 118 216
= 6656 1
imp 6657 80
= 6322 118
imp 6658 6659
= 349 2645
imp 6661 80
all 6662
imp 6663 80
+ 2650 103
= 403 6665
imp 6666 80
all 6667
imp 6668 80
imp 6669 80
imp 6664 6670
imp 6671 80
= 160 868
imp 6673 80
all 6674
imp 6675 80
+ 873 17
= 766 6677
imp 6678 80
all 6679
imp 6680 80
imp 6681 80
imp 6676 6682
imp 6683 80
imp 881 95
imp 6684 6685
= 160 939
imp 6687 80
all 6688
imp 6689 80
+ 944 17
= 749 6691
imp 6692 80
all 6693
imp 6694 80
imp 6695 80
imp 6690 6696
imp 6697 80
imp 952 95
imp 6698 6699
all 6700
* 237 749
s 6702
= 160 6703
imp 6704 80
all 6705
imp 6706 80
* 1 6703
+ 6708 17
= 756 6709
imp 6710 80
all 6711
imp 6712 80
imp 6713 80
imp 6707 6714
imp 6715 80
= 7 6703
imp 6717 80
all 6718
imp 6719 80
+ 6708 5
= 756 6721
imp 6722 80
all 6723
imp 6724 80
imp 6725 80
imp 6720 6726
imp 6727 80
imp 6728 95
imp 6716 6729
all 6730
all 6731
= 386 305
imp 6733 80
all 6734
imp 6735 80
imp 6736 80
imp 303 6737
imp 6738 80
= 386 317
imp 6740 80
all 6741
imp 6742 80
imp 6743 80
imp 316 6744
imp 6745 80
imp 6746 95
imp 6739 6747
all 6748
all 6749
all 6750
spec 330 865 1805
spec 6751 1056 6752
spec 6732 639 6753
spec 6701 1 6754
spec 6686 17 6755
mp 2658 6756 1805
mp 6672 6757 1805
imp 6323 80
imp 6759 6320
= 215 2630
imp 6761 80
all 6762
imp 6763 80
+ 2635 118
= 403 6765
imp 6766 80
all 6767
imp 6768 80
imp 6769 80
imp 6764 6770
imp 6771 80
= 349 3227
imp 6773 80
all 6774
imp 6775 80
+ 3232 103
= 766 6777
imp 6778 80
all 6779
imp 6780 80
imp 6781 80
imp 6776 6782
imp 6783 80
imp 3610 3267
imp 6784 6785
= 7 3271
imp 6787 80
all 6788
imp 6789 80
+ 3276 5
= 749 6791
imp 6792 80
all 6793
imp 6794 80
imp 6795 80
imp 6790 6796
imp 6797 80
imp 6798 95
imp 3284 6799
all 6800
spec 6732 381 6753
spec 6801 5 6802
spec 6786 103 6803
mp 2643 6804 1805
mp 6772 6805 1805
subst 6760 5 103 6806 1805
subst 6660 1 17 6758 6807
mp 6608 6655 6808
intro 6809
mp 3246 1805 1805
intro 6811
intro 6812
mp 6593 1805 6813
intro 6814
dne 6815
mp 3246 6810 6816
intro 6817
mp 2658 1805 1805
intro 6819
intro 6820
mp 6593 1805 6821
intro 6822
dne 6823
mp 2658 6818 6824
intro 6825
mp 6594 1805 1805
intro 6827
intro 6828
mp 6596 1805 6829
intro 6830
dne 6831
mp 6594 6826 6832
intro 6833
mp 2643 1805 1805
intro 6835
intro 6836
mp 6596 1805 6837
intro 6838
dne 6839
mp 2643 6834 6840
intro 6841
mp 6597 6842 1805
mp 6156 1805 6843
intro 6844
gen 6845
mp 6599 1805 6846
intro 6847
dne 6848
mp 6155 1805 6849
intro 6850
gen 6851
mp 6602 1805 6852
intro 6853
dne 6854
intro 6855
mp 1163 1805 1805
intro 6857
intro 6858
mp 1165 1805 6859
intro 6860
dne 6861
mp 1163 6856 6862
intro 6863
mp 1157 1805 1805
intro 6865
intro 6866
mp 1165 1805 6867
intro 6868
dne 6869
mp 1157 6864 6870
intro 6871
mp 1166 1805 1805
intro 6873
intro 6874
mp 1168 1805 6875
intro 6876
dne 6877
mp 1166 6872 6878
intro 6879
mp 1142 1805 1805
intro 6881
intro 6882
mp 1168 1805 6883
intro 6884
dne 6885
mp 1142 6880 6886
intro 6887
mp 1169 6888 1805
mp 5589 1805 6889
intro 6890
gen 6891
mp 1171 1805 6892
intro 6893
dne 6894
mp 37 1805 6895
intro 6896
gen 6897
mp 1174 1805 6898
intro 6899
dne 6900
intro 6901
intro 6902
gen 6903
gen 6904
gen 6905
gen 6906
gen 6907
gen 6908
mp 1194 6592 6909
intro 6910
= 18 25
= 1161 13
= 103 5
imp 6913 6914
all 6915
spec 46 5 1805
spec 6916 1 6917
spec 44 17 6918
+ 103 17
= 6920 1
= 1 126
refl 25
law 6923
subst 6922 25 103 1805 6924
subst 6921 103 25 6925 1805
mp 6912 6919 6926
intro 6927
mp 106 1805 1805
mp 1120 6928 6929
mp 95 1805 6930
intro 6931
= 17 103
= 126 1
= 6628 1
subst 6935 17 103 1805 1805
= 126 13
subst 6937 17 103 1805 6924
subst 6934 104 103 6936 6938
mp 1120 6928 6939
intro 6940
imp 6621 80
all 6942
imp 6943 80
= 119 5
imp 6945 80
all 6946
imp 6947 80
= 8 118
imp 6949 80
all 6950
imp 6951 80
imp 6952 6337
imp 6948 6953
spec 205 17 1805
spec 6954 103 6955
spec 6942 5 1805
mp 1118 6957 1805
intro 6958
mp 6944 6956 6959
spec 121 1 1805
mp 105 6961 1805
intro 6962
mp 123 6960 6963
mp 6933 6941 6964
mp 95 1805 6965
intro 6966
mp 106 6932 6967
intro 6968
dne 6969
intro 6970
mp 1117 1805 1805
mp 1118 6971 6972
mp 95 1805 6973
intro 6974
= 126 104
spec 44 103 6918
= 124 1
= 1 6628
refl 104
law 6980
subst 6979 104 17 1805 6981
subst 6978 17 104 6982 1805
mp 6976 6977 6983
intro 6984
subst 6934 103 17 1805 1805
= 6628 13
subst 6987 103 17 1805 6981
subst 6935 25 17 6986 6988
mp 105 6985 6989
intro 6990
= 3483 5
imp 6992 80
all 6993
imp 6994 80
imp 3192 6238
imp 6995 6996
spec 205 103 1805
spec 6997 17 6998
spec 121 5 1805
mp 1116 7000 1805
intro 7001
mp 123 6999 7002
spec 6942 1 1805
mp 1120 7004 1805
intro 7005
mp 6944 7003 7006
mp 5589 6991 7007
intro 7008
mp 1120 7009 6929
mp 95 1805 7010
intro 7011
mp 95 1805 6984
intro 7013
mp 106 7012 7014
intro 7015
dne 7016
mp 95 1805 7017
intro 7018
mp 1117 6975 7019
intro 7020
dne 7021
intro 7022
intro 7023
gen 7024
gen 7025
gen 7026
gen 7027
mp 1127 6911 7028
intro 7029
imp 5204 80
imp 3266 5605
imp 7032 80
imp 7033 80
imp 5261 7034
imp 7035 80
imp 7036 80
all 7037
imp 7038 80
imp 7039 80
all 7040
imp 7041 80
* 623 103
s 7043
= 160 7044
imp 7045 80
all 7046
imp 7047 80
* 1 7044
+ 7049 17
= 118 7050
imp 7051 80
all 7052
imp 7053 80
imp 7054 80
imp 7048 7055
imp 7056 80
* 5205 103
s 7058
= 438 7059
imp 7060 80
all 7061
imp 7062 80
* 1 7059
+ 7064 66
= 118 7065
imp 7066 80
all 7067
imp 7068 80
imp 7069 80
imp 7063 7070
imp 7071 80
imp 7072 80
imp 3266 7073
imp 7074 80
imp 7075 80
imp 7057 7076
imp 7077 80
imp 7078 80
all 7079
imp 7080 80
imp 7081 80
all 7082
spec 975 103 1805
mp 3520 7084 3522
= 216 56
imp 7086 80
imp 3303 7087
imp 7088 80
imp 7089 80
imp 5603 7090
imp 7091 80
imp 7092 80
all 7093
imp 7094 80
imp 7095 80
all 7096
imp 7097 80
= 381 56
imp 7099 80
imp 5777 7100
imp 7101 80
imp 7102 80
imp 5754 7103
imp 7104 80
imp 7105 80
all 7106
imp 7107 80
imp 7108 80
all 7109
imp 7110 80
= 3075 4467
imp 7112 80
all 7113
imp 7114 80
+ 4472 216
= 17 7116
imp 7117 80
all 7118
imp 7119 80
imp 7120 80
imp 7115 7121
imp 7122 80
imp 7123 5592
imp 7124 80
imp 7125 80
imp 348 7126
imp 7127 80
imp 7128 80
all 7129
imp 7130 80
imp 7131 80
all 7132
imp 7133 80
= 216 67
imp 7135 80
imp 3303 7136
imp 7137 80
imp 7138 80
imp 7134 7139
imp 7140 80
imp 7141 80
all 7142
imp 7143 80
spec 7109 5 1805
spec 7142 1 1805
= 216 341
imp 7147 80
all 7148
imp 7149 80
imp 7150 80
imp 339 7151
imp 7152 80
= 216 3448
imp 7154 80
all 7155
imp 7156 80
imp 7157 80
imp 3447 7158
imp 7159 80
= 1056 305
imp 7161 80
all 7162
imp 7163 80
imp 7164 80
imp 303 7165
imp 7166 80
= 1056 447
imp 7168 80
all 7169
imp 7170 80
imp 7171 80
imp 445 7172
imp 7173 80
imp 7174 80
imp 2603 7175
imp 7176 80
imp 7177 80
imp 7167 7178
imp 7179 80
imp 7180 80
all 7181
imp 7182 80
imp 7183 80
all 7184
imp 7185 80
imp 2576 7186
all 7187
imp 7188 80
imp 7160 7189
imp 7190 80
imp 7191 80
imp 7153 7192
imp 7193 80
imp 7194 80
all 7195
imp 7196 80
spec 5259 103 1805
* 51 103
s 7199
= 333 7200
imp 7201 80
all 7202
imp 7203 80
* 1 7200
+ 7205 51
= 118 7206
imp 7207 80
all 7208
imp 7209 80
imp 7210 80
imp 7204 7211
imp 7212 80
* 439 381
s 7214
= 438 7215
imp 7216 80
all 7217
imp 7218 80
* 1 7215
+ 7220 66
= 639 7221
imp 7222 80
all 7223
imp 7224 80
imp 7225 80
imp 7219 7226
imp 7227 80
imp 7228 80
imp 1030 7229
imp 7230 80
imp 7231 80
imp 2353 7232
imp 7233 80
imp 7234 80
all 7235
imp 7236 80
imp 7237 80
all 7238
imp 7239 80
imp 643 7240
all 7241
imp 7242 80
imp 7057 7243
imp 7244 80
imp 7245 80
imp 7213 7246
imp 7247 80
spec 7195 17 1805
mp 7213 1805 1805
mp 7057 1805 1805
* 439 639
s 7252
= 438 7253
imp 7254 80
all 7255
imp 7256 80
* 1 7253
+ 7258 66
= 1056 7259
imp 7260 80
all 7261
imp 7262 80
imp 7263 80
imp 7257 7264
imp 7265 80
imp 7266 80
imp 2603 7267
imp 7268 80
imp 7269 80
imp 1409 7270
imp 7271 80
imp 7272 80
all 7273
imp 7274 80
imp 7275 80
all 7276
imp 7277 80
imp 5635 7278
spec 7279 1 1805
+ 639 1
= 7281 1072
imp 7282 80
all 7283
imp 7284 80
= 160 1056
imp 7286 80
all 7287
imp 7288 80
+ 1056 1
= 7290 5
imp 7291 80
all 7292
imp 7293 80
imp 7294 177
imp 7289 7295
spec 2408 381 2409
spec 7296 623 7297
mp 643 7298 1805
spec 93 381 1805
mp 7285 7299 7300
mp 5224 7280 7301
intro 7302
gen 7303
mp 7242 7251 7304
intro 7305
mp 7245 7250 7306
intro 7307
mp 7248 7249 7308
intro 7309
mp 7197 7198 7310
intro 7311
mp 5261 1805 7312
mp 3266 1805 1805
= 3075 7059
imp 7315 80
all 7316
imp 7317 80
+ 7064 216
= 118 7319
imp 7320 80
all 7321
imp 7322 80
imp 7323 80
imp 7318 7324
imp 7325 80
* 5616 118
s 7327
= 6167 7328
imp 7329 80
all 7330
imp 7331 80
* 1 7328
+ 7333 381
= 216 7334
imp 7335 80
all 7336
imp 7337 80
imp 7338 80
imp 7332 7339
imp 7340 80
= 7 7328
imp 7342 80
all 7343
imp 7344 80
+ 7333 5
= 216 7346
imp 7347 80
all 7348
imp 7349 80
imp 7350 80
imp 7345 7351
imp 7352 80
= 216 1
imp 7353 7354
imp 7341 7355
* 5650 216
s 7357
= 160 7358
imp 7359 80
all 7360
imp 7361 80
* 1 7358
+ 7363 17
= 381 7364
imp 7365 80
all 7366
imp 7367 80
imp 7368 80
imp 7362 7369
imp 7370 80
= 7 7358
imp 7372 80
all 7373
imp 7374 80
+ 7363 5
= 381 7376
imp 7377 80
all 7378
imp 7379 80
imp 7380 80
imp 7375 7381
imp 7382 80
imp 7383 95
imp 7371 7384
all 7385
= 7 2340
imp 7387 80
all 7388
imp 7389 80
+ 2345 5
= 639 7391
imp 7392 80
all 7393
imp 7394 80
imp 7395 80
imp 7390 7396
imp 7397 80
imp 7398 95
imp 2353 7399
all 7400
all 7401
= 1056 317
imp 7403 80
all 7404
imp 7405 80
imp 7406 80
imp 316 7407
imp 7408 80
imp 7409 95
imp 7167 7410
all 7411
all 7412
all 7413
spec 330 103 1805
spec 7414 17 7415
spec 7402 217 7416
spec 7386 118 7417
spec 7356 56 7418
mp 7326 7419 1805
mp 7072 7420 1805
mp 5604 7314 7421
intro 7422
mp 7033 7313 7423
intro 7424
mp 7036 7146 7425
intro 7426
mp 7144 7145 7427
intro 7428
intro 7429
mp 7072 1805 1805
intro 7431
intro 7432
mp 7074 1805 7433
intro 7434
dne 7435
mp 7072 7430 7436
intro 7437
intro 7314
intro 7439
mp 7074 1805 7440
intro 7441
dne 7442
mp 3266 7438 7443
intro 7444
mp 7075 1805 1805
intro 7446
intro 7447
mp 7077 1805 7448
intro 7449
dne 7450
mp 7075 7445 7451
intro 7452
intro 7251
intro 7454
mp 7077 1805 7455
intro 7456
dne 7457
mp 7057 7453 7458
intro 7459
mp 7078 7460 1805
mp 7111 1805 7461
intro 7462
gen 7463
mp 7080 1805 7464
intro 7465
dne 7466
mp 7098 1805 7467
intro 7468
gen 7469
mp 7083 7085 7470
intro 7471
dne 7472
intro 7473
mp 976 1805 1805
intro 7475
intro 7476
mp 978 1805 7477
intro 7478
dne 7479
mp 976 7474 7480
intro 7481
mp 526 1805 1805
intro 7483
intro 7484
mp 978 1805 7485
intro 7486
dne 7487
mp 526 7482 7488
intro 7489
mp 979 1805 1805
intro 7491
intro 7492
mp 981 1805 7493
intro 7494
dne 7495
mp 979 7490 7496
intro 7497
mp 348 1805 1805
intro 7499
intro 7500
mp 981 1805 7501
intro 7502
dne 7503
mp 348 7498 7504
intro 7505
mp 982 7506 1805
mp 7042 1805 7507
intro 7508
gen 7509
mp 984 1805 7510
intro 7511
dne 7512
mp 7031 1805 7513
intro 7514
gen 7515
mp 987 1805 7516
intro 7517
dne 7518
intro 7519
gen 7520
gen 7521
gen 7522
gen 7523
gen 7524
mp 1115 7030 7525
intro 7526
= 5 51
= 17 51
s 4970
= 215 7530
imp 7531 80
all 7532
imp 7533 80
* 1 7530
+ 7535 118
= 103 7536
imp 7537 80
all 7538
imp 7539 80
imp 7540 80
imp 7534 7541
imp 7542 80
= 7 7530
imp 7544 80
all 7545
imp 7546 80
+ 7535 5
= 103 7548
imp 7549 80
all 7550
imp 7551 80
imp 7552 80
imp 7547 7553
imp 7554 80
imp 7555 6337
imp 7543 7556
= 160 7200
imp 7558 80
all 7559
imp 7560 80
+ 7205 17
= 118 7562
imp 7563 80
all 7564
imp 7565 80
imp 7566 80
imp 7561 7567
imp 7568 80
= 7 7200
imp 7570 80
all 7571
imp 7572 80
+ 7205 5
= 118 7574
imp 7575 80
all 7576
imp 7577 80
imp 7578 80
imp 7573 7579
imp 7580 80
imp 7581 95
imp 7569 7582
all 7583
= 381 305
imp 7585 80
all 7586
imp 7587 80
imp 7588 80
imp 303 7589
imp 7590 80
= 381 317
imp 7592 80
all 7593
imp 7594 80
imp 7595 80
imp 316 7596
imp 7597 80
imp 7598 95
imp 7591 7599
all 7600
all 7601
all 7602
spec 330 5 1805
spec 7603 1 7604
spec 328 0 7605
spec 7584 17 7606
spec 7557 51 7607
mp 361 7608 1805
mp 348 7609 1805
intro 7610
mp 905 1805 1805
intro 7612
intro 7613
mp 907 1805 7614
intro 7615
dne 7616
mp 905 7611 7617
intro 7618
mp 361 1805 1805
intro 7620
intro 7621
mp 907 1805 7622
intro 7623
dne 7624
mp 361 7619 7625
intro 7626
mp 908 1805 1805
intro 7628
intro 7629
mp 910 1805 7630
intro 7631
dne 7632
mp 908 7627 7633
intro 7634
mp 910 1805 7501
intro 7636
dne 7637
mp 348 7635 7638
intro 7639
mp 911 7640 1805
mp 7529 1805 7641
intro 7642
gen 7643
mp 913 1805 7644
intro 7645
dne 7646
mp 7528 1805 7647
intro 7648
gen 7649
mp 916 1805 7650
intro 7651
dne 7652
intro 7653
gen 7654
gen 7655
gen 7656
gen 7657
mp 922 7527 7658
intro 7659
subst 2422 1 0 1805 2513
mul0 5
law 7662
subst 3432 0 1 7661 7663
mp 837 1805 7664
intro 7665
intro 7666
gen 7667
gen 7668
mp 849 7660 7669
intro 7670
+ 17 51
+ 7672 1
+ 5 51
= 7673 7674
imp 7675 80
all 7676
imp 7677 80
+ 6628 1
= 7679 18
imp 7680 80
all 7681
imp 7682 80
= 119 17
imp 7684 80
all 7685
imp 7686 80
imp 7683 7687
all 7688
spec 157 5 1805
spec 7689 1 7690
spec 155 51 7691
= 160 7674
imp 7693 80
all 7694
imp 7695 80
= 7673 159
imp 7697 80
all 7698
imp 7699 80
+ 103 51
+ 7701 1
= 7702 237
imp 7703 80
all 7704
imp 7705 80
= 7702 5
imp 7707 80
all 7708
imp 7709 80
imp 2405 7710
imp 7706 7711
+ 1 51
+ 118 51
+ 7714 1
= 7715 17
imp 7716 80
all 7717
imp 7718 80
= 7715 5
imp 7720 80
all 7721
imp 7722 80
imp 99 7723
imp 7719 7724
all 7725
spec 116 7674 1805
spec 7726 6 7727
spec 7712 7713 7728
= 7674 6
= 7672 1
imp 7731 7710
spec 101 7674 1805
spec 7732 6 7733
+ 51 5
= 1 159
= 159 1
= 25 42
spec 15 5 1805
spec 7738 51 7739
= 1 7672
s 1410
+ 17 0
s 7743
= 7744 184
add0 5
law 7746
refl 7742
law 7748
subst 7745 1410 5 7747 7749
addS 5 0
law 7751
subst 7731 7742 6 7750 7752
refl 7674
law 7754
subst 7741 7674 6 7753 7755
subst 7737 7674 7735 7740 7756
refl 6
law 7758
subst 7736 6 7735 7757 7759
subst 7731 7735 6 7760 7740
mp 7730 7734 7761
mp 7700 7729 7762
= 7 7674
imp 7764 80
all 7765
imp 7766 80
= 349 159
imp 7768 80
all 7769
imp 7770 80
imp 177 2405
imp 7771 7772
= 215 17
imp 7774 80
all 7775
imp 7776 80
= 215 5
imp 7778 80
all 7779
imp 7780 80
imp 99 7781
imp 7777 7782
all 7783
spec 116 6 1805
spec 7784 184 7785
spec 7773 7713 7786
mp 164 7787 1805
= 184 7713
= 6 1
imp 7790 177
spec 101 184 1805
spec 7791 7713 7792
= 1 7674
spec 15 1 1805
spec 14 51 7795
refl 7713
law 7797
subst 7794 7713 1240 7796 7798
= 7674 1
s 1413
= 7742 184
add0 1
law 7803
refl 7801
law 7805
subst 7802 1413 1 7804 7806
addS 1 0
law 7808
subst 7800 7801 184 7807 7809
subst 7794 7713 184 7810 7798
subst 7790 7713 1240 7796 7811
subst 7790 1240 7713 7799 7812
mp 7789 7793 7813
mp 7767 7788 7814
mp 7696 7763 7815
mp 7678 7692 7816
intro 7817
gen 7818
gen 7819
mp 846 7671 7820
intro 7821
= 61 0
= 1 17
refl 5
law 7825
subst 7824 5 0 1805 7826
spec 49 1 1805
subst 7823 0 5 7827 7828
mp 837 1805 7829
intro 7830
intro 7831
gen 7832
gen 7833
mp 843 7822 7834
intro 7835
imp 3881 5194
imp 7837 80
imp 7838 80
imp 3867 7839
imp 7840 80
imp 7841 80
all 7842
imp 7843 80
imp 7844 80
all 7845
imp 7846 80
imp 5250 4308
imp 7848 80
imp 7849 80
imp 348 7850
imp 7851 80
imp 7852 80
all 7853
imp 7854 80
imp 7855 80
all 7856
imp 7857 80
imp 4463 5605
imp 7859 80
imp 7860 80
imp 7858 7861
imp 7862 80
imp 7863 80
all 7864
imp 7865 80
imp 7866 80
all 7867
imp 7868 80
imp 4463 7073
imp 7870 80
imp 7871 80
imp 7057 7872
imp 7873 80
imp 7874 80
all 7875
imp 7876 80
imp 7877 80
all 7878
spec 609 103 1805
mp 3520 7880 3522
* 217 3914
s 7882
= 160 7883
imp 7884 80
all 7885
imp 7886 80
* 1 7883
+ 7888 17
= 4078 7889
imp 7890 80
all 7891
imp 7892 80
imp 7893 80
imp 7887 7894
imp 7895 80
* 404 3914
s 7897
= 7 7898
imp 7899 80
all 7900
imp 7901 80
* 1 7898
+ 7903 5
= 4078 7904
imp 7905 80
all 7906
imp 7907 80
imp 7908 80
imp 7902 7909
imp 7910 80
imp 7911 425
imp 7912 80
imp 7913 80
imp 7896 7914
imp 7915 80
imp 7916 80
all 7917
imp 7918 80
imp 7919 80
all 7920
imp 7921 80
imp 7922 455
imp 7923 80
imp 7924 80
imp 312 7925
imp 7926 80
imp 7927 80
all 7928
imp 7929 80
imp 7930 80
all 7931
imp 7932 80
imp 385 7933
all 7934
imp 7935 80
imp 380 7936
imp 7937 80
imp 7938 80
imp 348 7939
imp 7940 80
imp 7941 80
all 7942
imp 7943 80
imp 7944 80
all 7945
imp 7946 80
imp 7947 455
imp 7948 80
imp 7949 80
imp 312 7950
imp 7951 80
imp 7952 80
all 7953
imp 7954 80
imp 7955 80
all 7956
imp 7957 80
imp 4484 7958
all 7959
imp 7960 80
imp 4480 7961
imp 7962 80
imp 7963 80
imp 348 7964
imp 7965 80
imp 7966 80
all 7967
imp 7968 80
imp 7969 80
all 7970
imp 7971 80
imp 4521 7087
imp 7973 80
imp 7974 80
imp 7972 7975
imp 7976 80
imp 7977 80
all 7978
imp 7979 80
imp 7980 80
all 7981
imp 7982 80
* 217 4078
s 7984
= 160 7985
imp 7986 80
all 7987
imp 7988 80
v n22
* 1 7985
+ 7991 17
= 7990 7992
imp 7993 80
all 7994
imp 7995 80
imp 7996 80
imp 7989 7997
imp 7998 80
* 404 4078
s 8000
= 7 8001
imp 8002 80
all 8003
imp 8004 80
* 1 8001
+ 8006 5
= 7990 8007
imp 8008 80
all 8009
imp 8010 80
imp 8011 80
imp 8005 8012
imp 8013 80
imp 8014 425
imp 8015 80
imp 8016 80
imp 7999 8017
imp 8018 80
imp 8019 80
all 8020
imp 8021 80
imp 8022 80
all 8023
imp 8024 80
imp 8025 455
imp 8026 80
imp 8027 80
imp 312 8028
imp 8029 80
imp 8030 80
all 8031
imp 8032 80
imp 8033 80
all 8034
imp 8035 80
imp 385 8036
all 8037
imp 8038 80
imp 380 8039
imp 8040 80
imp 8041 80
imp 348 8042
imp 8043 80
imp 8044 80
all 8045
imp 8046 80
imp 8047 80
all 8048
imp 8049 80
imp 8050 455
imp 8051 80
imp 8052 80
imp 312 8053
imp 8054 80
imp 8055 80
all 8056
imp 8057 80
imp 8058 80
all 8059
imp 8060 80
imp 5702 8061
all 8062
imp 8063 80
imp 5698 8064
imp 8065 80
imp 8066 80
imp 348 8067
imp 8068 80
imp 8069 80
all 8070
imp 8071 80
imp 8072 80
all 8073
imp 8074 80
imp 5702 4562
all 8076
imp 8077 80
imp 6226 8078
imp 8079 80
imp 8080 80
imp 348 8081
imp 8082 80
imp 8083 80
all 8084
imp 8085 80
imp 8086 80
all 8087
imp 8088 80
imp 8089 7100
imp 8090 80
imp 8091 80
imp 8075 8092
imp 8093 80
imp 8094 80
all 8095
imp 8096 80
imp 8097 80
all 8098
imp 8099 80
imp 7123 7961
imp 8101 80
imp 8102 80
imp 348 8103
imp 8104 80
imp 8105 80
all 8106
imp 8107 80
imp 8108 80
all 8109
imp 8110 80
imp 4521 7136
imp 8112 80
imp 8113 80
imp 8111 8114
imp 8115 80
imp 8116 80
all 8117
imp 8118 80
spec 8098 5 1805
spec 8117 1 1805
imp 3842 7175
imp 8122 80
imp 8123 80
imp 7167 8124
imp 8125 80
imp 8126 80
all 8127
imp 8128 80
imp 8129 80
all 8130
imp 8131 80
imp 2576 8132
all 8133
imp 8134 80
imp 7160 8135
imp 8136 80
imp 8137 80
imp 7153 8138
imp 8139 80
imp 8140 80
all 8141
imp 8142 80
spec 7856 103 1805
imp 711 7229
imp 8145 80
imp 8146 80
imp 2353 8147
imp 8148 80
imp 8149 80
all 8150
imp 8151 80
imp 8152 80
all 8153
imp 8154 80
imp 643 8155
all 8156
imp 8157 80
imp 7057 8158
imp 8159 80
imp 8160 80
imp 7213 8161
imp 8162 80
spec 8141 17 1805
imp 3842 7267
imp 8165 80
imp 8166 80
imp 1409 8167
imp 8168 80
imp 8169 80
all 8170
imp 8171 80
imp 8172 80
all 8173
imp 8174 80
imp 5635 8175
spec 8176 1 1805
mp 5224 8177 7301
intro 8178
gen 8179
mp 8157 7251 8180
intro 8181
mp 8160 7250 8182
intro 8183
mp 8163 8164 8184
intro 8185
mp 8143 8144 8186
intro 8187
mp 7858 1805 8188
mp 4463 1805 1805
mp 5604 8190 7421
intro 8191
mp 7860 8189 8192
intro 8193
mp 7863 8121 8194
intro 8195
mp 8119 8120 8196
intro 8197
intro 8198
mp 7870 1805 7433
intro 8200
dne 8201
mp 7072 8199 8202
intro 8203
intro 8190
intro 8205
mp 7870 1805 8206
intro 8207
dne 8208
mp 4463 8204 8209
intro 8210
mp 7871 1805 1805
intro 8212
intro 8213
mp 7873 1805 8214
intro 8215
dne 8216
mp 7871 8211 8217
intro 8218
mp 7873 1805 7455
intro 8220
dne 8221
mp 7057 8219 8222
intro 8223
mp 7874 8224 1805
mp 8100 1805 8225
intro 8226
gen 8227
mp 7876 1805 8228
intro 8229
dne 8230
mp 7983 1805 8231
intro 8232
gen 8233
mp 7879 7881 8234
intro 8235
dne 8236
intro 8237
mp 610 1805 1805
intro 8239
intro 8240
mp 612 1805 8241
intro 8242
dne 8243
mp 610 8238 8244
intro 8245
mp 612 1805 7485
intro 8247
dne 8248
mp 526 8246 8249
intro 8250
mp 613 1805 1805
intro 8252
intro 8253
mp 615 1805 8254
intro 8255
dne 8256
mp 613 8251 8257
intro 8258
mp 615 1805 7501
intro 8260
dne 8261
mp 348 8259 8262
intro 8263
mp 616 8264 1805
mp 7869 1805 8265
intro 8266
gen 8267
mp 618 1805 8268
intro 8269
dne 8270
mp 7847 1805 8271
intro 8272
gen 8273
mp 621 1805 8274
intro 8275
dne 8276
intro 8277
gen 8278
gen 8279
gen 8280
gen 8281
mp 836 7836 8282
intro 8283
mp 493 1805 1805
intro 8285
intro 8286
mp 495 1805 8287
intro 8288
dne 8289
mp 493 7611 8290
intro 8291
mp 495 1805 7622
intro 8293
dne 8294
mp 361 8292 8295
intro 8296
mp 496 1805 1805
intro 8298
intro 8299
mp 498 1805 8300
intro 8301
dne 8302
mp 496 8297 8303
intro 8304
mp 498 1805 7501
intro 8306
dne 8307
mp 348 8305 8308
intro 8309
mp 499 8310 1805
mp 7529 1805 8311
intro 8312
gen 8313
mp 501 1805 8314
intro 8315
dne 8316
mp 7528 1805 8317
intro 8318
gen 8319
mp 504 1805 8320
intro 8321
dne 8322
intro 8323
gen 8324
gen 8325
gen 8326
mp 510 8284 8327
intro 8328
* 299 1
+ 8330 5
= 8331 216
imp 8332 80
all 8333
imp 8334 80
imp 8335 80
imp 316 8336
imp 8337 80
+ 8330 17
= 8339 216
imp 8340 80
all 8341
imp 8342 80
imp 8343 80
imp 303 8344
imp 8345 80
* 214 216
s 8347
= 349 8348
imp 8349 80
all 8350
imp 8351 80
* 8348 1
+ 8353 103
= 8354 381
imp 8355 80
all 8356
imp 8357 80
imp 8358 80
imp 8352 8359
imp 8360 80
= 7 8348
imp 8362 80
all 8363
imp 8364 80
+ 8353 5
= 8366 381
imp 8367 80
all 8368
imp 8369 80
imp 8370 80
imp 8365 8371
imp 8372 80
imp 8373 3267
imp 8361 8374
= 160 2355
imp 8376 80
all 8377
imp 8378 80
* 2355 1
+ 8380 17
= 8381 639
imp 8382 80
all 8383
imp 8384 80
imp 8385 80
imp 8379 8386
imp 8387 80
+ 8380 5
= 8389 639
imp 8390 80
all 8391
imp 8392 80
imp 8393 80
imp 2359 8394
imp 8395 80
imp 8396 95
imp 8388 8397
all 8398
= 243 1056
imp 8400 80
all 8401
imp 8402 80
imp 8403 80
imp 241 8404
imp 8405 80
= 255 1056
imp 8407 80
all 8408
imp 8409 80
imp 8410 80
imp 254 8411
imp 8412 80
imp 8413 95
imp 8406 8414
all 8415
all 8416
spec 267 118 1805
spec 8417 269 8418
spec 8399 5 8419
spec 8375 1 8420
* 1 8348
+ 8422 5
= 381 8423
imp 8424 80
all 8425
imp 8426 80
imp 8427 80
imp 8365 8428
imp 8429 80
imp 8430 8373
* 159 381
s 8432
= 7 8433
imp 8434 80
all 8435
imp 8436 80
* 1 8433
+ 8438 5
= 639 8439
imp 8440 80
all 8441
imp 8442 80
imp 8443 80
imp 8437 8444
imp 8445 80
* 8433 1
+ 8447 5
= 8448 639
imp 8449 80
all 8450
imp 8451 80
imp 8452 80
imp 8437 8453
imp 8454 80
imp 8446 8455
all 8456
= 1056 276
imp 8458 80
all 8459
imp 8460 80
imp 8461 80
imp 274 8462
imp 8463 80
= 285 1056
imp 8465 80
all 8466
imp 8467 80
imp 8468 80
imp 274 8469
imp 8470 80
imp 8464 8471
all 8472
all 8473
spec 296 118 1805
spec 8474 103 8475
spec 8457 17 8476
spec 8431 5 8477
mp 312 8478 1805
mp 8346 8421 8479
spec 8431 1 8477
mp 324 8481 1805
mp 8338 8480 8482
intro 8483
intro 8484
gen 8485
gen 8486
gen 8487
gen 8488
gen 8489
mp 331 8329 8490
intro 8491
mp 274 1805 1805
intro 8493
intro 8494
mp 282 1805 8495
intro 8496
dne 8497
mp 274 1805 8498
mp 280 1805 1805
intro 8500
intro 8501
mp 282 1805 8502
intro 8503
dne 8504
spec 8341 1 1805
* 299 5
+ 8507 17
= 8508 1
subst 6161 118 276 1805 6163
= 8508 42
= 8330 304
spec 63 270 1805
spec 8512 1 8513
refl 285
law 8515
subst 8511 284 275 8514 8516
subst 8509 276 118 8510 8517
mp 286 8506 8518
intro 8519
mp 8343 1805 8520
intro 8521
gen 8522
mp 279 8505 8523
intro 8524
dne 8525
mp 289 8499 8526
intro 8527
intro 8528
gen 8529
gen 8530
gen 8531
gen 8532
mp 297 8492 8533
intro 8534
imp 227 80
all 8536
+ 222 17
= 223 8538
= 3244 1161
imp 8540 6155
= 6322 13
= 216 5
imp 8542 8543
all 8544
spec 46 103 1805
spec 8545 17 8546
spec 8541 222 8547
* 217 17
+ 8549 118
= 8550 1
* 217 1
+ 8552 103
+ 8549 103
= 8553 8554
= 8 103
imp 8556 80
all 8557
imp 8558 80
imp 8559 3267
imp 112 8560
spec 205 5 1805
spec 8561 1 8562
= 349 217
imp 8564 80
all 8565
imp 8566 80
= 215 623
imp 8568 80
all 8569
imp 8570 80
+ 366 103
= 8572 381
+ 8552 118
= 8574 381
imp 8575 195
imp 8573 8576
imp 8571 8577
= 3075 1072
imp 8579 80
all 8580
imp 8581 80
+ 624 118
= 8583 639
* 623 1
+ 8585 216
= 8586 639
imp 8587 195
imp 8584 8588
imp 8582 8589
all 8590
= 6167 1316
imp 8592 80
all 8593
imp 8594 80
+ 2558 216
= 8596 1056
* 1072 1
+ 8598 17
= 8599 1056
imp 8600 195
imp 8597 8601
imp 8595 8602
all 8603
all 8604
= 215 866
imp 8606 80
all 8607
imp 8608 80
+ 3099 103
= 8610 865
* 1316 1
+ 8612 17
= 8613 865
imp 8614 195
imp 8611 8615
imp 8609 8616
all 8617
all 8618
all 8619
= 223 403
= 226 403
imp 8622 195
imp 8621 8623
imp 221 8624
all 8625
all 8626
all 8627
all 8628
spec 235 216 1805
spec 8629 118 8630
spec 8620 17 8631
spec 8605 103 8632
spec 8591 1 8633
spec 8578 5 8634
mp 8567 8635 1805
mp 227 8636 1805
mp 224 8637 1805
mp 99 8563 8638
= 3075 623
imp 8640 80
all 8641
imp 8642 80
= 8550 381
= 8553 381
imp 8645 8559
imp 8644 8646
imp 8643 8647
= 6167 1072
imp 8649 80
all 8650
imp 8651 80
+ 624 216
= 8653 639
+ 8585 118
= 8655 639
imp 8656 195
imp 8654 8657
imp 8652 8658
all 8659
= 6191 1316
imp 8661 80
all 8662
imp 8663 80
+ 2558 381
= 8665 1056
imp 8666 8601
imp 8664 8667
all 8668
all 8669
spec 8620 103 8631
spec 8670 17 8671
spec 8660 5 8672
spec 8648 1 8673
mp 221 8674 1805
mp 224 8675 1805
mp 227 8676 1805
mp 195 8639 8677
subst 7824 5 1 8678 7826
subst 2422 1 5 8679 2513
refl 8538
law 8681
subst 8555 5 1 8680 8682
= 1 8572
refl 226
law 8685
subst 8684 226 216 1805 8686
subst 6157 226 8538 8683 8687
subst 8551 216 8538 8688 1805
mp 8539 8548 8689
mp 5589 1805 8690
intro 8691
gen 8692
mp 8537 1805 8693
intro 8694
dne 8695
mp 37 1805 8696
intro 8697
gen 8698
mp 246 1805 8699
intro 8700
dne 8701
intro 8702
mp 259 1805 1805
intro 8704
intro 8705
mp 261 1805 8706
intro 8707
dne 8708
mp 259 8703 8709
intro 8710
mp 254 1805 1805
intro 8712
intro 8713
mp 261 1805 8714
intro 8715
dne 8716
mp 254 8711 8717
intro 8718
mp 262 8719 1805
intro 8720
mp 247 1805 1805
intro 8722
intro 8723
mp 249 1805 8724
intro 8725
dne 8726
mp 247 8721 8727
intro 8728
mp 241 1805 1805
intro 8730
intro 8731
mp 249 1805 8732
intro 8733
dne 8734
mp 241 8729 8735
intro 8736
mp 250 8737 1805
intro 8738
intro 8739
gen 8740
gen 8741
gen 8742
gen 8743
mp 268 8535 8744
intro 8745
s 8550
+ 8747 1
= 8748 8550
imp 8749 80
all 8750
imp 8751 80
spec 172 223 1805
+ 8572 1
= 8754 8550
imp 8755 80
all 8756
imp 8757 80
= 8748 8572
imp 8759 80
all 8760
imp 8761 80
+ 7043 216
s 8763
+ 8764 1
* 623 17
+ 8766 118
= 8765 8767
imp 8768 80
all 8769
imp 8770 80
+ 8767 1
= 8772 5
imp 8773 80
all 8774
imp 8775 80
= 8765 5
imp 8777 80
all 8778
imp 8779 80
imp 8776 8780
imp 8771 8781
* 1072 118
+ 8783 381
s 8784
+ 8785 1
= 8786 17
imp 8787 80
all 8788
imp 8789 80
= 8786 5
imp 8791 80
all 8792
imp 8793 80
imp 99 8794
imp 8790 8795
all 8796
s 223
spec 116 8798 1805
spec 8797 226 8799
spec 8782 223 8800
+ 8549 217
+ 8802 1
= 8803 8572
imp 8804 80
all 8805
imp 8806 80
= 8748 8802
imp 8808 80
all 8809
imp 8810 80
+ 7043 623
= 8765 8812
imp 8813 80
all 8814
imp 8815 80
+ 8812 1
= 8817 5
imp 8818 80
all 8819
imp 8820 80
imp 8821 8780
imp 8816 8822
+ 222 214
spec 8797 8824 8799
spec 8823 226 8825
+ 8549 214
+ 8827 1
= 8828 8802
imp 8829 80
all 8830
imp 8831 80
= 8748 8827
imp 8833 80
all 8834
imp 8835 80
+ 7043 217
= 8765 8837
imp 8838 80
all 8839
imp 8840 80
+ 8837 1
= 8842 5
imp 8843 80
all 8844
imp 8845 80
imp 8846 8780
imp 8841 8847
+ 222 237
spec 8797 8849 8799
spec 8848 8824 8850
= 8798 8849
= 8747 1
imp 8853 8780
spec 101 8798 1805
spec 8854 8849 8855
= 1 8827
addS 222 103
law 8858
refl 8849
law 8860
subst 8857 8849 8798 8859 8861
mp 8852 8856 8862
mp 8836 8851 8863
+ 8549 1
= 8865 8549
imp 8866 80
all 8867
imp 8868 80
+ 7043 1
= 8870 7043
imp 8871 80
all 8872
imp 8873 80
= 3075 5
imp 8875 80
all 8876
imp 8877 80
+ 7043 5
= 8842 8879
imp 8880 80
all 8881
imp 8882 80
imp 8878 8883
imp 8874 8884
+ 8783 1
= 8886 8783
imp 8887 80
all 8888
imp 8889 80
+ 8783 17
+ 8891 1
+ 8783 5
= 8892 8893
imp 8894 80
all 8895
imp 8896 80
imp 99 8897
imp 8890 8898
all 8899
* 1316 216
+ 8901 1
= 8902 103
imp 8903 80
all 8904
imp 8905 80
+ 8901 17
+ 8907 1
= 8908 126
imp 8909 80
all 8910
imp 8911 80
imp 99 8912
imp 8906 8913
all 8914
all 8915
spec 135 222 1805
spec 8916 222 8917
spec 8900 237 8918
spec 8885 214 8919
spec 83 222 1805
mp 8869 8920 8921
mp 221 8922 1805
mp 8832 8864 8923
mp 8811 8826 8924
+ 366 1
= 8926 8572
imp 8927 80
all 8928
imp 8929 80
= 8803 366
imp 8931 80
all 8932
imp 8933 80
= 8817 8766
imp 8935 80
all 8936
imp 8937 80
+ 8766 1
= 8939 5
imp 8940 80
all 8941
imp 8942 80
imp 8943 8821
imp 8938 8944
+ 8783 1072
+ 8946 1
= 8947 17
imp 8948 80
all 8949
imp 8950 80
= 8947 5
imp 8952 80
all 8953
imp 8954 80
imp 99 8955
imp 8951 8956
all 8957
spec 116 8824 1805
spec 8958 225 8959
spec 8945 226 8960
* 217 159
+ 8962 1
= 8963 366
imp 8964 80
all 8965
imp 8966 80
= 8803 8962
imp 8968 80
all 8969
imp 8970 80
* 623 237
= 8817 8972
imp 8973 80
all 8974
imp 8975 80
+ 8972 1
= 8977 5
imp 8978 80
all 8979
imp 8980 80
imp 8981 8821
imp 8976 8982
* 214 6
spec 8958 8984 8959
spec 8983 225 8985
= 8824 8984
= 8802 1
imp 8988 8821
spec 101 8824 1805
spec 8989 8984 8990
= 1 8962
mulS 214 5
law 8993
refl 8984
law 8995
subst 8992 8984 8824 8994 8996
mp 8987 8991 8997
mp 8971 8986 8998
= 3075 217
imp 9000 80
all 9001
imp 9002 80
= 6167 623
imp 9004 80
all 9005
imp 9006 80
= 8977 624
imp 9008 80
all 9009
imp 9010 80
imp 2405 9011
imp 9007 9012
= 6191 1072
imp 9014 80
all 9015
imp 9016 80
* 1072 17
+ 9018 1
= 9019 2558
imp 9020 80
all 9021
imp 9022 80
imp 99 9023
imp 9017 9024
all 9025
+ 1316 1
= 9027 103
imp 9028 80
all 9029
imp 9030 80
* 1316 17
+ 9032 1
= 9033 139
imp 9034 80
all 9035
imp 9036 80
imp 99 9037
imp 9031 9038
all 9039
all 9040
spec 148 214 1805
spec 9041 214 9042
spec 9026 6 9043
spec 9013 1 9044
spec 83 214 1805
mp 9003 9045 9046
mp 177 9047 1805
mp 8967 8999 9048
mp 8934 8961 9049
= 226 226
spec 8928 17 1805
mp 9051 9052 8686
intro 9053
mp 8930 9050 9054
mp 8807 8925 9055
mp 8762 8801 9056
= 226 223
= 8572 1
imp 9059 8776
spec 101 226 1805
spec 9060 223 9061
= 1 8550
refl 223
law 9064
subst 9063 223 216 1805 9065
subst 9059 216 223 9066 1805
mp 9058 9062 9067
mp 8758 9057 9068
mp 8752 8753 9069
intro 9070
imp 195 80
spec 212 1 1805
spec 211 5 9073
mp 9072 9074 1805
mp 177 9071 9075
intro 9076
dne 9077
intro 9078
intro 9079
intro 9080
gen 9081
gen 9082
gen 9083
gen 9084
gen 9085
gen 9086
mp 236 8746 9087
intro 9088
imp 2422 80
spec 200 5 3193
imp 112 80
imp 9092 8559
spec 197 5 1805
spec 9093 1 9094
mp 191 9095 1805
mp 195 9091 9096
imp 3267 112
spec 101 5 1805
spec 9098 1 9099
subst 2422 1 5 1805 2513
mp 95 9100 9101
mp 99 1805 9102
intro 9103
mp 9090 9097 9104
intro 9105
gen 9106
gen 9107
mp 213 9089 9108
intro 9109
= 160 17
imp 9111 80
all 9112
imp 9113 80
spec 172 5 1805
spec 7784 1 7785
spec 2407 5 9116
imp 3267 80
imp 9118 2405
imp 112 9119
spec 201 5 1805
spec 9120 1 9121
mp 99 9122 1805
mp 178 9123 1805
mp 177 9117 9124
mp 195 9125 1805
mp 9114 9115 9126
intro 9127
dne 9128
intro 9129
intro 9130
gen 9131
gen 9132
mp 206 9110 9133
intro 9134
spec 189 1 1805
mp 183 9136 1805
= 215 103
imp 9138 80
all 9139
imp 9140 80
spec 9139 1 1805
+ 214 5
= 9143 1
= 1 124
refl 126
law 9146
subst 9145 126 17 1805 9147
subst 3428 17 126 9148 3430
= 9143 119
subst 7824 5 184 1805 7826
+ 51 1161
+ 103 184
+ 118 6
= 1 9154
= 9154 1
+ 103 1240
+ 118 7735
= 9158 1
+ 51 104
+ 51 6628
= 9161 1240
= 119 3244
spec 15 103 1805
spec 9163 1 9164
refl 9160
law 9166
subst 9162 104 1161 9165 9167
+ 118 1240
+ 51 119
= 9169 9170
+ 216 8
+ 5 3483
= 9172 9173
all 9174
spec 34 103 1805
spec 9175 51 9176
spec 9171 1 9177
subst 9159 9160 9152 9168 9178
= 9154 119
refl 9153
law 9181
subst 9180 184 1240 7812 9182
subst 9156 9157 9152 9179 9183
subst 9155 9153 9152 9184 9182
+ 51 103
+ 9186 1
+ 51 118
+ 9188 5
= 9189 1
+ 9188 1
= 9191 9170
+ 7735 1
+ 51 8
= 9193 9194
all 9195
spec 23 51 1805
spec 9196 103 9197
spec 9192 1 9198
subst 9190 9160 9152 9168 9199
= 9143 13
= 214 1
spec 9163 51 9164
= 1 7714
= 7714 1
+ 103 0
s 9206
+ 118 0
s 9208
= 9209 184
add0 103
law 9211
refl 9207
law 9213
subst 9210 9206 103 9212 9214
addS 103 0
law 9216
subst 9205 9207 237 9215 9217
refl 7701
law 9219
subst 9204 7701 237 9218 9220
subst 9202 7701 9186 9203 9221
refl 349
law 9223
subst 9201 237 9186 9222 9224
subst 9144 9187 9152 9200 9225
subst 9144 9152 9153 9185 9226
subst 9150 184 5 9151 9227
subst 9144 126 17 9149 9228
mp 2398 9142 9229
intro 9230
mp 9141 1805 9231
intro 9232
gen 9233
mp 187 9137 9234
intro 9235
dne 9236
mp 2401 1805 9237
intro 9238
= 103 104
= 1 9206
add0 17
law 9242
refl 7743
law 9244
subst 9241 7743 17 9243 9245
subst 9240 0 1 7661 9246
subst 6337 25 5 1805 9247
mp 37 1805 9248
intro 9249
dne 9250
mp 2401 1805 9251
intro 9252
mp 183 9239 9253
intro 9254
dne 9255
mp 2401 1805 9256
intro 9257
gen 9258
mp 98 1805 9259
intro 9260
dne 9261
intro 9262
intro 9263
gen 9264
gen 9265
mp 202 9135 9266
intro 9267
imp 177 80
= 8 159
imp 9270 80
all 9271
imp 9272 80
imp 9269 9273
all 9274
imp 197 9275
all 9276
imp 88 80
= 8 0
imp 9279 80
all 9280
imp 9281 80
imp 9278 9282
all 9283
ind 197
mp 88 1805 2413
intro 9286
dne 9287
intro 9288
gen 9289
mp 9284 9285 9290
= 25 237
imp 9292 80
all 9293
imp 9294 80
= 8 214
imp 9296 80
all 9297
imp 9298 80
spec 166 1 1805
spec 165 17 9300
imp 6948 80
imp 9302 6952
spec 9303 1 1805
= 215 6
imp 9305 80
all 9306
imp 9307 80
imp 6948 9308
spec 166 17 1805
spec 9309 1 9310
mp 112 9311 1805
subst 7781 184 5 9151 9312
mp 2401 1805 9313
intro 9314
mp 9092 9304 9315
mp 8559 9301 9316
subst 9299 184 5 9151 9317
mp 9295 1805 9318
intro 9319
gen 9320
mp 187 9137 9321
intro 9322
dne 9323
mp 9273 1805 9324
intro 9325
= 8 237
imp 9327 80
all 9328
imp 9329 80
spec 88 6 1805
subst 9330 0 1 7661 9331
mp 9273 1805 9332
intro 9333
mp 183 9326 9334
intro 9335
dne 9336
intro 9337
gen 9338
intro 9339
gen 9340
mp 9277 9291 9341
mp 198 9268 9342
intro 9343
= 184 0
imp 9345 80
= 6 184
imp 9347 80
all 9348
imp 9349 80
imp 9346 9350
imp 189 9351
all 9352
= 0 184
imp 9354 80
all 9355
imp 9356 80
imp 1847 9357
ind 189
mp 1817 1805 2315
intro 9360
dne 9361
intro 9362
mp 9358 9359 9363
= 184 184
spec 9348 1 1805
refl 184
law 9367
mp 9365 9366 9368
intro 9369
intro 9370
intro 9371
gen 9372
mp 9353 9364 9373
mp 190 9344 9374
intro 9375
mp 177 9117 1805
spec 101 1 1805
spec 100 5 9378
subst 7824 5 1 1805 7826
mp 2422 9379 9380
mp 195 9377 9381
mp 9114 9115 9382
intro 9383
intro 9384
gen 9385
gen 9386
mp 181 9376 9387
intro 9388
nz 1
law 9390
+ 5 184
= 9392 1410
+ 1 6
= 9394 1413
= 6 0
imp 9395 9396
+ 1 159
= 9398 13
= 159 5
imp 9399 9400
all 9401
spec 46 184 1805
spec 9402 0 9403
spec 9397 5 9404
+ 17 6
= 9406 1
+ 159 5
= 9408 1
= 1 7743
refl 1410
law 9411
subst 9410 1410 5 7747 9412
subst 9409 5 1410 9413 1805
+ 51 13
= 1 9408
+ 51 17
+ 9417 5
= 9418 1
+ 51 18
= 9420 1240
spec 7738 1 7739
refl 9194
law 9423
subst 9421 8 13 9422 9424
+ 9417 1
+ 51 25
= 9426 9427
spec 9196 5 9197
spec 9428 1 9429
subst 9419 9194 9415 9425 9430
= 9408 13
refl 7
law 9433
subst 9432 6 7735 7757 9434
subst 9409 9193 9415 9431 9435
subst 9416 7 9415 9436 9434
+ 5 1240
+ 17 7735
= 9439 1
+ 17 1240
= 9441 9427
+ 103 8
+ 5 104
= 9443 9444
all 9445
spec 34 5 1805
spec 9446 51 9447
spec 9442 1 9448
subst 9440 9194 9415 9425 9449
= 9406 25
refl 9392
law 9452
subst 9451 184 1240 7812 9453
subst 9407 9438 9415 9450 9454
subst 9407 9415 7 9437 9455
subst 9407 7 1410 9414 9456
mp 9393 9405 9457
mp 9345 9391 9458
mp 80 1805 9459
intro 9460
gen 9461
mp 170 1805 9462
intro 9463
dne 9464
intro 9465
gen 9466
mp 173 9389 9467
intro 9468
spec 7769 1 1805
+ 237 5
= 9471 184
subst 6922 25 5 1805 6924
subst 7824 5 25 9473 7826
= 9471 1
+ 51 42
s 25
s 126
= 1 9478
= 9478 1
+ 42 51
+ 1158 51
= 9482 1
+ 1 9417
= 9438 9194
spec 34 1 1805
spec 33 51 9486
spec 9485 17 9487
+ 1 7672
+ 5 7701
= 9490 8
= 104 1161
spec 15 17 1805
spec 9492 51 9493
refl 9489
law 9495
subst 9491 7672 9417 9494 9496
+ 1158 1
= 9498 9444
spec 23 1 1805
spec 22 17 9500
spec 9499 51 9501
subst 9483 9489 9484 9497 9502
subst 9483 9484 9476 9488 9503
s 42
= 1 9482
+ 42 0
s 9507
+ 1158 0
s 9509
= 9510 184
add0 42
law 9512
refl 9508
law 9514
subst 9511 9507 42 9513 9515
addS 42 0
law 9517
subst 9483 9508 9505 9516 9518
refl 9481
law 9520
subst 9506 9481 9505 9519 9521
= 9478 184
spec 9492 1 9493
refl 9477
law 9525
subst 9523 25 42 9524 9526
subst 9480 9505 9481 9522 9527
subst 9480 9481 9476 9504 9528
subst 9479 9477 9476 9529 9526
+ 9186 5
= 9531 1
+ 51 126
= 9533 1240
refl 9427
law 9535
subst 9534 25 42 9524 9536
= 9187 9160
spec 9196 17 9197
spec 9538 1 9539
subst 9532 9427 9476 9537 9540
= 9471 13
= 237 1
= 1 7701
= 7701 1
= 9207 184
refl 7744
law 9547
subst 9546 7743 17 9243 9548
addS 17 0
law 9550
subst 9545 7744 159 9549 9551
refl 7672
law 9553
subst 9544 7672 159 9552 9554
subst 9543 7672 9417 9494 9555
refl 160
law 9557
subst 9542 159 9417 9556 9558
subst 9475 9426 9476 9541 9559
subst 9475 9476 9477 9530 9560
subst 9472 25 5 9474 9561
mp 161 9470 9562
intro 9563
mp 7771 1805 9564
intro 9565
gen 9566
mp 98 1805 9567
intro 9568
dne 9569
intro 9570
gen 9571
gen 9572
mp 167 9469 9573
intro 9574
+ 104 5
= 9576 18
= 7679 104
= 6628 103
imp 9578 9579
+ 216 17
+ 9581 1
= 9582 8
= 9581 5
imp 9583 9584
all 9585
spec 40 104 1805
spec 9586 17 9587
spec 9580 5 9588
+ 6628 17
= 9590 1
+ 1 1158
+ 124 5
= 1 9593
= 9593 1
+ 6606 5
= 9596 1
+ 5 1161
spec 9446 1 9447
spec 32 103 9599
+ 17 6628
= 9601 25
refl 9444
law 9603
subst 9602 104 1161 9165 9604
+ 6606 1
+ 17 119
= 9606 9607
= 150 9443
all 9609
spec 23 5 1805
spec 9610 103 9611
spec 9608 1 9612
subst 9597 9444 9598 9605 9613
subst 9597 9598 9592 9600 9614
= 9593 13
spec 9163 5 9164
refl 150
law 9618
subst 9616 126 1158 9617 9619
subst 9595 9498 9592 9615 9620
subst 9594 150 9592 9621 9619
+ 1161 5
+ 3241 17
= 9624 1
+ 1 126
+ 5 124
= 9627 8
refl 9626
law 9629
subst 9628 126 1158 9617 9630
+ 3241 1
+ 5 119
= 9632 9633
spec 22 103 9500
spec 9634 5 9635
subst 9625 9626 9592 9631 9636
= 9590 42
refl 9576
law 9639
subst 9638 104 1161 9165 9640
subst 9591 9623 9592 9637 9641
subst 9591 9592 150 9622 9642
subst 9591 150 18 1805 9643
mp 9577 9589 9644
mp 105 6961 9645
intro 9646
mp 123 1805 9647
intro 9648
gen 9649
mp 153 1805 9650
intro 9651
dne 9652
intro 9653
gen 9654
gen 9655
gen 9656
mp 158 9575 9657
intro 9658
* 216 103
+ 9660 1
= 9661 137
imp 9662 80
all 9663
imp 9664 80
* 381 118
+ 9666 1
= 9667 9660
imp 9668 80
all 9669
imp 9670 80
* 5 103
* 118 1
+ 9672 9673
+ 9660 9674
= 9675 137
spec 9669 9674 1805
* 17 118
+ 9678 61
+ 9666 9679
= 9680 6165
+ 381 17
= 1 9682
refl 6625
law 9684
subst 9683 6625 118 1805 9685
subst 6161 118 6625 9686 6163
* 9682 5
+ 9678 9688
+ 9666 9689
* 9682 1
= 9690 9691
subst 3428 17 104 6982 3430
= 9690 1
* 1 216
* 103 216
+ 9672 9696
+ 9695 9697
+ 61 9698
* 6625 104
* 9682 6628
= 1 9701
= 9701 1
* 6319 1161
+ 17 381
* 9705 3241
= 9706 1
+ 61 9672
+ 9695 9696
+ 9708 9709
* 5 17
+ 9711 9678
* 5 381
* 118 381
+ 9713 9714
+ 9712 9715
= 9716 1
+ 9672 9709
+ 61 9718
+ 9678 9715
+ 9711 9720
+ 9711 1
= 9721 9722
+ 9713 1
+ 9678 9724
+ 9678 1
+ 9713 9726
= 9725 9727
+ 9696 8
+ 9696 1
+ 5 9730
= 9729 9731
all 9732
spec 34 9672 1805
spec 9733 9695 9734
spec 9728 9696 9735
refl 9719
law 9737
subst 9723 9718 9698 9736 9738
+ 9712 1
+ 9711 9726
= 9740 9741
* 17 103
+ 9743 5
+ 9744 1
+ 9743 8
= 9745 9746
all 9747
spec 23 61 1805
spec 9748 9672 9749
spec 9742 9709 9750
subst 9717 9719 9699 9739 9751
* 5 1161
* 216 1161
+ 9753 9754
* 17 3241
* 381 3241
+ 9756 9757
= 9758 1
+ 9708 9754
+ 9712 9757
= 9761 9740
= 9757 1
* 216 1
+ 9764 9660
* 381 5
+ 9766 9666
= 9767 1
+ 9695 9660
+ 9713 9666
= 9770 9724
* 381 1
* 1 381
= 9772 9773
spec 63 216 1805
spec 9774 103 9775
refl 9769
law 9777
subst 9771 9660 9696 9776 9778
+ 1 9666
= 9767 9780
spec 9774 1 9775
refl 9765
law 9783
subst 9781 9764 9695 9782 9784
subst 9768 9769 9709 9779 9785
* 381 8
+ 9766 9772
= 9787 9788
* 639 8
* 639 5
* 639 1
+ 9791 9792
= 9790 9793
all 9794
spec 71 216 1805
spec 9795 1 9796
spec 9789 103 9797
subst 9763 9765 9709 9786 9798
refl 9760
law 9800
subst 9762 9754 9709 9799 9801
+ 1 9757
= 9758 9803
= 9756 1
+ 56 9672
+ 66 9678
+ 1 9678
= 9807 9808
* 1 17
= 67 9810
spec 63 5 1805
spec 9811 1 9812
refl 9806
law 9814
subst 9809 56 61 9813 9815
* 103 8
+ 139 3177
= 9817 9818
all 9819
spec 71 5 1805
spec 9820 1 9821
spec 69 103 9822
subst 9805 9806 9708 9816 9823
refl 9755
law 9825
subst 9804 9753 9708 9824 9826
subst 9759 9760 9710 9802 9827
* 9705 1
+ 67 9772
= 9829 9830
* 126 1
+ 3177 56
= 9832 9833
all 9834
spec 77 5 1805
spec 9835 216 9836
spec 9831 1161 9837
subst 9707 9755 9710 9828 9838
subst 9707 9710 9699 9752 9839
* 6319 104
* 9705 6628
= 9842 9829
refl 9841
law 9844
subst 9843 104 1161 9165 9845
* 1 6628
= 9701 9847
+ 1 381
= 3492 9849
spec 15 216 1805
spec 9850 5 9851
refl 9700
law 9853
subst 9848 6625 6319 9852 9854
subst 9703 9841 9704 9846 9855
subst 9703 9704 9699 9840 9856
subst 9702 9700 9699 9857 9854
+ 9695 9672
+ 61 9859
+ 9696 9860
+ 9713 9678
+ 9711 9862
+ 9714 9863
= 9864 1
+ 9696 9859
+ 61 9866
+ 9714 9862
+ 9711 9868
= 9869 9722
= 9868 1
+ 9696 9672
+ 9695 9872
+ 9714 9678
+ 9713 9874
= 9875 9724
+ 9714 1
+ 1 9714
= 9877 9878
spec 15 9696 1805
spec 9879 9672 9880
refl 9873
law 9882
subst 9876 9872 9697 9881 9883
+ 9714 9724
+ 9713 9877
= 9885 9886
* 216 639
+ 9888 8
+ 9888 1
+ 5 9890
= 9889 9891
all 9892
spec 34 9696 1805
spec 9893 9695 9894
spec 9887 9672 9895
subst 9871 9873 9698 9884 9896
refl 9867
law 9898
subst 9870 9866 9698 9897 9899
+ 9714 9722
+ 9711 9877
= 9901 9902
spec 9893 61 9894
spec 9903 9859 9904
subst 9865 9867 9699 9900 9905
* 6625 1
+ 9672 9907
+ 9696 9908
+ 9714 9689
= 9910 9877
= 9689 1
+ 61 9695
+ 9672 9913
+ 9711 9713
+ 9678 9915
= 9916 1
+ 9672 9695
+ 61 9918
+ 9678 9713
+ 9711 9920
= 9921 9722
= 9726 9808
spec 15 9672 1805
spec 9923 9695 9924
refl 9919
law 9926
subst 9922 9918 9859 9925 9927
+ 9678 9722
= 9929 9741
spec 9733 61 9734
spec 9930 9695 9931
subst 9917 9919 9860 9928 9932
= 9689 9726
= 9688 1
* 6319 1
* 9705 5
= 9937 1
+ 56 9764
+ 66 9766
= 9940 1
+ 61 9764
+ 9711 9766
= 9943 9722
refl 9942
law 9945
subst 9944 9764 9695 9782 9946
+ 1 9766
= 9940 9948
refl 9939
law 9950
subst 9949 56 61 9813 9951
subst 9941 9942 9913 9947 9952
spec 9831 1 9837
subst 9938 9939 9913 9953 9954
= 9688 61
refl 9907
law 9957
subst 9956 6625 6319 9852 9958
subst 9935 9936 9913 9955 9959
refl 9908
law 9961
subst 9934 9907 9913 9960 9962
subst 9912 9914 9860 9933 9963
refl 9909
law 9965
subst 9911 9908 9860 9964 9966
+ 1 9689
= 9690 9968
+ 9660 9908
refl 9970
law 9971
subst 9969 9660 9696 9776 9972
subst 9694 9909 9861 9967 9973
subst 9694 9861 9699 9906 9974
subst 9694 9699 9700 9858 9975
subst 9692 104 17 9693 9976
subst 9681 6625 118 9687 9977
mp 9676 9677 9978
intro 9979
mp 9671 1805 9980
intro 9981
gen 9982
mp 107 1805 9983
intro 9984
dne 9985
mp 9665 1805 9986
intro 9987
gen 9988
mp 122 1805 9989
intro 9990
dne 9991
intro 9992
intro 9993
gen 9994
gen 9995
gen 9996
gen 9997
mp 149 9659 9998
intro 9999
+ 216 103
+ 10001 1
= 10002 124
imp 10003 80
all 10004
imp 10005 80
+ 381 118
+ 10007 1
= 10008 10001
imp 10009 80
all 10010
imp 10011 80
+ 10001 8
= 10013 124
spec 10010 8 1805
+ 10007 18
= 10016 1161
+ 9682 1
= 10016 10018
= 10016 1
+ 5 6609
+ 1 10021
+ 6625 104
+ 9682 6628
= 1 10024
= 10024 1
+ 6319 1161
+ 9705 3241
= 10028 1
+ 1 6609
+ 5 10030
spec 32 6609 9599
+ 216 1161
+ 5 10033
+ 381 3241
+ 17 10035
= 10036 25
= 10035 1
+ 1 10001
+ 5 10007
= 10040 8
spec 9850 103 9851
refl 10039
law 10043
subst 10041 10001 6609 10042 10044
+ 381 8
+ 5 3492
= 10046 10047
+ 639 8
+ 5 7281
= 10049 10050
all 10051
spec 34 216 1805
spec 10052 1 10053
spec 10048 103 10054
subst 10038 10039 10030 10045 10055
refl 10034
law 10057
subst 10037 10033 10030 10056 10058
+ 9705 1
+ 17 3492
= 10060 10061
spec 9610 216 9611
spec 10062 1161 10063
subst 10029 10034 10031 10059 10064
subst 10029 10031 10022 10032 10065
+ 6319 104
+ 9705 6628
= 10068 10060
refl 10067
law 10070
subst 10069 104 1161 9165 10071
+ 1 6628
= 10024 10073
refl 10023
law 10075
subst 10074 6625 6319 9852 10076
subst 10026 10067 10027 10072 10077
subst 10026 10027 10022 10066 10078
subst 10025 10023 10022 10079 10076
+ 6609 13
+ 6615 420
= 10082 1
+ 1 6319
+ 103 10084
+ 5 9705
+ 118 10086
= 10087 1
+ 103 6319
+ 1 10089
+ 118 9705
+ 5 10091
= 10092 8
+ 118 25
= 10094 9607
spec 9175 5 9176
spec 10095 216 10096
refl 10090
law 10098
subst 10093 10089 10021 10097 10099
+ 118 8
= 10101 9633
spec 9175 1 9176
spec 10102 6319 10103
subst 10088 10090 10022 10100 10104
+ 216 13
+ 103 10106
+ 381 420
+ 118 10108
= 10109 119
= 10108 1
+ 1 6625
+ 5 9682
= 10113 8
refl 10112
law 10115
subst 10114 6625 6319 9852 10116
spec 10048 5 10054
subst 10111 10112 10084 10117 10118
refl 10107
law 10120
subst 10110 10106 10084 10119 10121
+ 6615 1
+ 118 3492
= 10123 10124
+ 6625 1
= 10126 9172
all 10127
spec 23 103 1805
spec 10128 216 10129
spec 10125 13 10130
subst 10083 10107 10085 10122 10131
subst 10083 10085 10022 10105 10132
+ 6609 8
+ 6615 18
= 10135 10123
refl 10134
law 10137
subst 10136 8 13 9422 10138
+ 1 18
= 10016 10140
refl 10013
law 10142
subst 10141 10001 6609 10042 10143
subst 10020 10134 10081 10139 10144
subst 10020 10081 10022 10133 10145
subst 10020 10022 10023 10080 10146
subst 10019 104 17 9693 10147
subst 10017 6625 118 9687 10148
mp 10014 10015 10149
intro 10150
mp 10012 1805 10151
intro 10152
gen 10153
mp 107 1805 10154
intro 10155
dne 10156
mp 10006 1805 10157
intro 10158
gen 10159
mp 122 1805 10160
intro 10161
dne 10162
intro 10163
intro 10164
gen 10165
gen 10166
gen 10167
gen 10168
mp 136 10000 10169
intro 10170
= 3483 103
imp 10172 80
all 10173
imp 10174 80
= 10101 17
spec 10173 8 1805
+ 216 18
= 10178 1
= 10178 13
= 1 9581
refl 6628
law 10182
subst 10181 6628 103 1805 10183
subst 3055 103 6628 10184 6305
+ 1 3241
+ 9581 5
= 1 10187
= 10187 1
+ 6612 5
= 10190 1
+ 5 3244
spec 32 118 9599
+ 17 6625
= 10194 25
= 3483 6322
spec 15 118 1805
spec 10196 1 10197
refl 9633
law 10199
subst 10195 119 3244 10198 10200
+ 6612 1
+ 17 3483
= 10202 10203
spec 9610 118 9611
spec 10204 1 10205
subst 10191 9633 10192 10201 10206
subst 10191 10192 10186 10193 10207
= 10187 13
spec 10196 5 10197
refl 7679
law 10211
subst 10209 6628 3241 10210 10212
subst 10189 9632 10186 10208 10213
subst 10188 7679 10186 10214 10212
+ 118 13
+ 216 420
= 10217 1
+ 5 9581
= 10219 8
refl 10073
law 10221
subst 10220 6628 3241 10210 10222
all 10048
spec 34 118 1805
spec 10224 1 10225
spec 9174 5 10226
subst 10218 10073 10186 10223 10227
= 10178 3483
refl 10101
law 10230
subst 10229 8 13 9422 10231
subst 10179 10216 10186 10228 10232
subst 10179 10186 7679 10215 10233
subst 10180 6628 103 10185 10234
subst 10179 104 17 9693 10235
mp 10176 10177 10236
intro 10237
mp 10175 1805 10238
intro 10239
gen 10240
mp 107 1805 10241
intro 10242
dne 10243
mp 7687 1805 10244
intro 10245
gen 10246
mp 107 1805 10247
intro 10248
dne 10249
intro 10250
intro 10251
gen 10252
gen 10253
gen 10254
mp 117 10171 10255
intro 10256
spec 97 0 1805
= 7743 1
subst 10259 5 1 1805 7747
mp 1411 10258 10260
intro 10261
intro 10262
gen 10263
gen 10264
mp 102 10257 10265
intro 10266
= 7713 184
spec 91 51 1805
= 1 6
subst 10270 184 1240 7812 9368
subst 7800 1240 184 10271 7796
mp 10268 10269 10272
intro 10273
gen 10274
mp 94 10267 10275
intro 10276
spec 86 1 1805
spec 3 1 1805
mp 3 10278 10279
intro 10280
gen 10281
mp 89 10277 10282
intro 10283
= 1413 1
spec 81 0 1805
mp 10285 10286 7804
intro 10287
gen 10288
mp 84 10284 10289
intro 10290
* 6920 5
= 10292 1
* 1 18
* 5 6920
= 10295 1
+ 9810 61
+ 9672 9711
= 10298 1
+ 67 61
+ 139 9711
+ 139 1
= 10301 10302
spec 63 1 1805
spec 62 5 10304
refl 10300
law 10306
subst 10303 61 56 10305 10307
+ 1 9711
= 10298 10309
spec 62 17 10304
refl 10297
law 10312
subst 10310 9810 67 10311 10313
subst 10299 10300 74 10308 10314
* 5 104
+ 9672 56
= 10316 10317
spec 71 1 1805
spec 70 17 10319
spec 10318 5 10320
subst 10296 10297 74 10315 10321
* 6920 1
* 1 6920
= 10323 10324
spec 63 18 1805
spec 10325 1 10326
subst 10293 10294 74 10322 10327
gen 10328
gen 10329
gen 10330
mp 78 10291 10331
intro 10332
* 17 9392
* 17 184
+ 66 10335
= 10334 10336
imp 69 10337
all 10338
* 5 1413
* 5 0
+ 56 10341
= 10340 10342
ind 69
* 17 1410
= 10345 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 10349 10350
* 17 0
= 1 10352
refl 10341
law 10354
subst 10353 10341 0 7663 10355
refl 10348
law 10357
subst 10351 0 10341 10356 10358
= 1 10349
add0 56
law 10361
subst 10360 10348 56 10362 10358
subst 10347 10348 10342 10359 10363
= 10345 67
refl 10340
law 10366
subst 10365 1413 1 7804 10367
subst 10346 56 10342 10364 10368
mp 10343 10344 10369
* 103 9406
= 10371 1
* 17 9
s 18
* 103 10374
= 10375 1
+ 65 17
* 103 18
+ 10378 103
= 10379 1
+ 68 17
+ 6158 139
+ 10382 103
= 10383 1
+ 67 17
+ 66 10385
+ 139 103
+ 6158 10387
+ 6158 1
= 10388 10389
* 103 6
= 1 10391
mulS 17 1
law 10393
refl 10335
law 10395
subst 10392 10335 10385 10394 10396
refl 10386
law 10398
subst 10390 10385 10335 10397 10399
+ 10382 1
+ 6158 10302
= 10401 10402
+ 6159 5
+ 10404 1
+ 6159 8
= 10405 10406
all 10407
spec 23 66 1805
spec 10408 67 10409
spec 10403 17 10410
subst 10384 10386 10336 10400 10411
= 10379 1161
refl 10377
law 10414
subst 10413 65 68 1805 10415
subst 10380 10381 10336 10412 10416
mulS 17 8
law 10418
subst 10376 10377 10336 10417 10419
= 10371 3177
addS 5 1
law 10422
refl 10334
law 10424
subst 10421 9392 9 10423 10425
subst 10372 10373 10336 10420 10426
intro 10427
gen 10428
mp 10339 10370 10429
gen 10430
gen 10431
mp 72 10333 10432
intro 10433
* 5 184
* 184 5
= 10435 10436
imp 62 10437
all 10438
* 1 0
= 10440 48
ind 62
= 10341 1
* 0 5
= 1 10444
refl 48
law 10446
subst 10445 48 0 7828 10447
mul0 1
law 10449
subst 10443 0 48 10448 10450
mp 10441 10442 10451
* 17 6
= 10453 1
+ 56 5
+ 66 17
= 10456 1
+ 61 5
* 6 17
= 1 10459
spec 59 1 1805
spec 58 5 10461
refl 10436
law 10463
subst 10460 10436 10458 10462 10464
= 10456 42
refl 10455
law 10467
subst 10466 56 61 1805 10468
subst 10457 10458 10436 10465 10469
mulS 5 1
law 10471
subst 10454 10455 10436 10470 10472
intro 10473
gen 10474
mp 10439 10452 10475
gen 10476
mp 64 10434 10477
intro 10478
* 6 184
+ 10435 184
= 10480 10481
imp 58 10482
all 10483
* 184 0
+ 10440 0
= 10485 10486
ind 58
* 6 0
= 10489 1
+ 10341 0
= 1 10491
add0 10440
law 10493
refl 10486
law 10495
subst 10492 10486 10440 10494 10496
= 1 10341
refl 10440
law 10499
subst 10498 10440 0 10450 10500
subst 4872 10440 10486 10497 10501
mul0 184
law 10503
subst 10490 0 10486 10502 10504
mp 10487 10488 10505
* 159 6
= 10507 1
+ 55 6
* 159 5
+ 10510 159
= 10511 1
+ 57 6
+ 66 5
+ 10514 159
= 10515 1
+ 57 5
s 10517
+ 10514 17
s 10519
= 10520 1
+ 10455 1
s 10522
+ 10456 5
s 10524
= 10525 1
+ 10455 184
+ 10456 6
= 10528 9394
= 1 10453
refl 10435
law 10531
subst 10530 10435 10455 10472 10532
refl 10527
law 10534
subst 10529 10455 10435 10533 10535
= 1 10528
addS 10455 1
law 10538
subst 10537 10527 10523 10539 10535
subst 10526 10527 10481 10536 10540
= 10520 184
+ 10514 1
+ 10350 5
= 10543 10544
+ 6158 5
+ 10546 1
+ 10389 5
= 10547 10548
all 10549
spec 29 56 1805
spec 10550 1 10551
spec 10545 5 10552
refl 10518
law 10554
subst 10542 10517 10522 10553 10555
subst 10521 10523 10481 10541 10556
addS 57 5
law 10558
subst 10516 10518 10481 10557 10559
= 10511 9398
refl 10509
law 10562
subst 10561 55 57 1805 10563
subst 10512 10513 10481 10560 10564
mulS 6 1
law 10566
subst 10508 10509 10481 10565 10567
intro 10568
gen 10569
mp 10484 10506 10570
gen 10571
mp 60 10479 10572
intro 10573
* 51 184
= 10575 184
imp 53 10576
all 10577
* 51 0
= 10579 0
ind 53
mul0 51
law 10582
mp 10580 10581 10583
* 51 6
= 10585 1
+ 52 51
+ 334 51
= 10588 1
+ 52 0
s 10590
+ 334 0
s 10592
= 10593 1
s 52
= 335 184
refl 10595
law 10597
subst 10596 52 1 1805 10598
= 10593 184
add0 52
law 10601
refl 10591
law 10603
subst 10600 10590 52 10602 10604
subst 10594 10595 184 10599 10605
addS 52 0
law 10607
subst 10589 10591 184 10606 10608
mulS 51 1
law 10610
subst 10586 10587 184 10609 10611
intro 10612
gen 10613
mp 10578 10584 10614
mp 54 10574 10615
intro 10616
* 0 184
= 10618 0
imp 49 10619
all 10620
* 0 0
= 10622 0
ind 49
mul0 0
law 10625
mp 10623 10624 10626
* 0 6
= 10628 1
+ 48 0
+ 10444 0
= 10631 1
add0 48
law 10633
subst 10632 48 0 1805 10634
mulS 0 1
law 10636
subst 10629 10630 0 10635 10637
intro 10638
gen 10639
mp 10621 10627 10640
mp 50 10617 10641
intro 10642
= 104 25
imp 10644 5589
= 119 8
= 118 5
imp 10646 10647
all 10648
spec 40 17 1805
spec 10649 5 10650
spec 10645 1 10651
spec 14 5 7795
subst 1159 13 8 10653 1805
subst 6934 42 8 10654 9524
mp 36 10652 10655
intro 10656
gen 10657
gen 10658
gen 10659
mp 47 10643 10660
intro 10661
+ 17 184
= 10663 9392
imp 10664 37
imp 38 10665
all 10666
= 1410 1413
imp 10668 95
ind 38
subst 10259 1413 1 7804 1805
subst 3267 1410 1 10671 9413
intro 10672
mp 10669 10670 10673
= 9477 9
inj 25 8
law 10676
+ 103 6
= 10678 1
subst 10679 9392 9 10423 1805
= 1 10678
addS 17 1
law 10682
refl 10663
law 10684
subst 10681 10663 9477 10683 10685
subst 9480 10663 9 10680 10686
mp 10675 10677 10687
mp 36 1805 10688
intro 10689
intro 10690
gen 10691
mp 10667 10674 10692
gen 10693
gen 10694
mp 41 10662 10695
intro 10696
+ 103 18
= 10698 1
+ 6920 5
= 10700 1
+ 420 1
+ 17 103
+ 10703 1
+ 17 104
= 10704 10705
spec 9610 17 9611
spec 10706 1 10707
= 10700 13
spec 9492 5 9493
refl 19
law 10711
subst 10709 18 420 10710 10712
subst 10701 10702 31 10708 10713
= 1 10700
+ 6920 1
+ 103 25
= 10716 10717
= 7679 10101
all 10719
spec 23 17 1805
spec 10720 5 10721
spec 10718 1 10722
subst 10715 19 20 10723 10712
subst 10699 19 31 10714 10724
gen 10725
gen 10726
gen 10727
mp 35 10697 10728
intro 10729
+ 17 13
+ 126 17
= 1 10732
spec 10720 1 10721
spec 9609 5 10734
refl 26
law 10736
subst 10733 26 10731 10735 10737
= 10698 104
refl 20
law 10740
subst 10739 8 13 9422 10741
subst 10699 10731 26 10738 10742
subst 10701 20 26 10743 10723
gen 10744
gen 10745
gen 10746
mp 30 10730 10747
intro 10748
+ 18 184
+ 17 9392
= 10750 10751
imp 21 10752
all 10753
+ 8 0
+ 5 1413
= 10755 10756
ind 21
+ 18 0
= 10759 1
= 1 1410
refl 1413
law 10762
subst 10761 1413 1 7804 10763
refl 8
law 10765
subst 6912 1 1413 10764 10766
add0 8
law 10768
subst 10760 8 10756 10767 10769
mp 10757 10758 10770
+ 6920 6
= 10772 1
s 19
s 10700
= 10775 1
s 20
s 10698
= 10778 1
+ 17 9
+ 103 10374
= 10781 104
= 1 9406
subst 10783 9392 9 10423 9453
refl 10780
law 10785
subst 10782 9 9392 10784 10786
= 1 10781
addS 17 8
law 10789
subst 10788 10780 10777 10790 10786
subst 10779 10780 10751 10787 10791
= 10775 184
refl 10774
law 10794
subst 10793 19 20 1805 10795
subst 10776 10777 10751 10792 10796
addS 18 1
law 10798
subst 10773 10774 10751 10797 10799
intro 10800
gen 10801
mp 10754 10771 10802
gen 10803
gen 10804
mp 24 10749 10805
intro 10806
+ 184 5
= 9392 10808
imp 14 10809
all 10810
= 1413 2
ind 14
+ 0 5
= 1 10814
refl 2
law 10816
subst 10815 2 1 10279 10817
subst 1411 1 2 10818 7804
mp 10812 10813 10819
= 10374 1
s 13
+ 6 17
= 1 10823
spec 11 1 1805
spec 10 5 10825
refl 10808
law 10827
subst 10824 10808 10822 10826 10828
= 10374 184
refl 9
law 10831
subst 10830 8 13 1805 10832
subst 10821 10822 10808 10829 10833
subst 9407 9 10808 10834 10423
intro 10835
gen 10836
mp 10811 10820 10837
gen 10838
mp 16 10807 10839
intro 10840
+ 6 184
s 9392
= 10842 10843
imp 10 10844
all 10845
+ 184 0
= 10847 7801
ind 10
+ 6 0
= 10850 1
subst 9347 1 1413 10764 9368
add0 184
law 10853
subst 10851 184 7801 10852 10854
mp 10848 10849 10855
+ 159 6
= 10857 1
s 7
s 9408
= 10860 1
s 9
s 10374
= 10863 184
refl 10862
law 10865
subst 10864 9 9392 10784 10866
= 10860 184
refl 10859
law 10869
subst 10868 7 9 1805 10870
subst 10861 10862 10843 10867 10871
addS 6 1
law 10873
subst 10858 10859 10843 10872 10874
intro 10875
gen 10876
mp 10846 10856 10877
gen 10878
mp 12 10841 10879
intro 10880
+ 0 184
= 10882 184
imp 3 10883
all 10884
+ 0 0
= 10886 0
ind 3
add0 0
law 10889
mp 10887 10888 10890
+ 0 6
= 10892 1
s 2
s 10814
= 10895 184
refl 10894
law 10897
subst 10896 2 1 1805 10898
addS 0 1
law 10900
subst 10893 10894 184 10899 10901
intro 10902
gen 10903
mp 10885 10891 10904
mp 4 10881 10905"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 1 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)) → False)) → False) → False)) → False) → (((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((n6 + 0) = n7) → False) → ((n7 + 0) = n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))) → ((n3 = 0) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)))) ∧ ((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))))))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) ∧ ((((n6 + 0) = n7) → False) → ((n7 + 0) = n6)))))) → False))))) → ((n3 = 0) → False))))))) :=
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
