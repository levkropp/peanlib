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
s 27
* 28 5
s 29
= 25 30
imp 31 9
all 32
imp 33 9
* 3 30
+ 35 23
= 13 36
imp 37 9
all 38
imp 39 9
imp 40 9
imp 34 41
imp 42 9
s 5
+ 44 3
v n5
s 46
= 45 47
imp 48 9
all 49
imp 50 9
s 13
+ 52 3
* 24 26
s 54
= 53 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 13
= 46 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
v n11
* 47 69
s 70
= 53 71
imp 72 9
all 73
imp 74 9
v n12
* 3 71
+ 77 13
= 76 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 75 83
imp 84 9
v n10
s 86
* 87 69
s 88
= 45 89
imp 90 9
all 91
imp 92 9
* 3 89
+ 94 5
= 76 95
imp 96 9
all 97
imp 98 9
imp 99 9
imp 93 100
imp 101 9
+ 5 13
= 103 3
imp 104 9
+ 3 13
= 106 5
imp 105 107
imp 108 9
imp 102 109
imp 110 9
imp 111 9
imp 85 112
imp 113 9
imp 114 9
all 115
imp 116 9
imp 117 9
all 118
imp 119 9
* 13 5
s 121
+ 122 3
s 24
* 124 26
s 125
= 123 126
imp 127 9
all 128
imp 129 9
* 3 126
+ 131 121
= 46 132
imp 133 9
all 134
imp 135 9
imp 136 9
imp 130 137
imp 138 9
imp 139 9
imp 120 140
imp 141 9
imp 142 9
imp 68 143
imp 144 9
imp 145 9
all 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 51 151
all 152
imp 153 9
imp 43 154
imp 155 9
imp 156 9
imp 22 157
imp 158 9
imp 159 9
all 160
imp 161 9
imp 162 9
all 163
imp 164 9
+ 27 3
v n6
s 167
* 168 5
s 169
= 166 170
imp 171 9
all 172
imp 173 9
* 3 170
+ 175 26
= 13 176
imp 177 9
all 178
imp 179 9
imp 180 9
imp 174 181
imp 182 9
v n7
= 45 184
imp 185 9
all 186
imp 187 9
v n13
* 47 189
s 190
= 53 191
imp 192 9
all 193
imp 194 9
v n14
* 3 191
+ 197 13
= 196 198
imp 199 9
all 200
imp 201 9
imp 202 9
imp 195 203
imp 204 9
s 76
* 206 189
s 207
= 45 208
imp 209 9
all 210
imp 211 9
* 3 208
+ 213 5
= 196 214
imp 215 9
all 216
imp 217 9
imp 218 9
imp 212 219
imp 220 9
imp 221 109
imp 222 9
imp 223 9
imp 205 224
imp 225 9
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
imp 232 140
imp 233 9
imp 234 9
imp 68 235
imp 236 9
imp 237 9
all 238
imp 239 9
imp 240 9
all 241
imp 242 9
imp 188 243
all 244
imp 245 9
imp 183 246
imp 247 9
imp 248 9
imp 22 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 254 9
all 255
imp 256 9
v n8
* 168 258
s 259
= 53 260
imp 261 9
all 262
imp 263 9
v n9
* 3 260
+ 266 13
= 265 267
imp 268 9
all 269
imp 270 9
imp 271 9
imp 264 272
imp 273 9
s 184
* 275 258
s 276
= 45 277
imp 278 9
all 279
imp 280 9
* 3 277
+ 282 5
= 265 283
imp 284 9
all 285
imp 286 9
imp 287 9
imp 281 288
imp 289 9
imp 290 109
imp 291 9
imp 292 9
imp 274 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 298 9
all 299
imp 300 9
* 5 3
= 13 302
imp 303 9
imp 301 304
imp 305 9
imp 306 9
imp 257 307
imp 308 9
imp 309 9
all 310
imp 311 9
imp 312 9
all 313
imp 314 9
imp 165 315
all 316
all 317
all 318
all 319
all 320"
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
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
+ 234 1
s 211
* 347 5
s 348
= 346 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 112
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
= 7 214
imp 363 89
all 364
imp 365 89
v n11
* 214 367
s 368
= 160 369
imp 370 89
all 371
imp 372 89
v n12
* 1 369
+ 375 17
= 374 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 373 381
imp 382 89
v n10
s 384
* 385 367
s 386
= 7 387
imp 388 89
all 389
imp 390 89
* 1 387
+ 392 5
= 374 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
+ 5 17
= 401 1
imp 402 89
= 42 5
imp 403 404
imp 405 89
imp 400 406
imp 407 89
imp 408 89
imp 383 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
s 69
+ 418 1
s 234
* 420 127
s 421
= 419 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 69
= 213 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 417 436
imp 437 89
imp 438 89
imp 309 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
imp 366 447
all 448
imp 449 89
imp 362 450
imp 451 89
imp 452 89
imp 345 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 458 89
all 459
hyp
v n7
s 462
* 463 5
s 464
= 212 465
imp 466 89
all 467
imp 468 89
* 1 465
+ 470 127
= 17 471
imp 472 89
all 473
imp 474 89
imp 475 89
imp 469 476
imp 477 89
v n8
= 7 479
imp 480 89
all 481
imp 482 89
v n14
* 214 484
s 485
= 160 486
imp 487 89
all 488
imp 489 89
v n15
* 1 486
+ 492 17
= 491 493
imp 494 89
all 495
imp 496 89
imp 497 89
imp 490 498
imp 499 89
v n13
s 501
* 502 484
s 503
= 7 504
imp 505 89
all 506
imp 507 89
* 1 504
+ 509 5
= 491 510
imp 511 89
all 512
imp 513 89
imp 514 89
imp 508 515
imp 516 89
imp 517 406
imp 518 89
imp 519 89
imp 500 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 436
imp 529 89
imp 530 89
imp 309 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 483 539
all 540
imp 541 89
imp 478 542
imp 543 89
imp 544 89
imp 345 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
v n9
* 463 554
s 555
= 160 556
imp 557 89
all 558
imp 559 89
* 1 556
+ 561 17
= 384 562
imp 563 89
all 564
imp 565 89
imp 566 89
imp 560 567
imp 568 89
s 479
* 570 554
s 571
= 7 572
imp 573 89
all 574
imp 575 89
* 1 572
+ 577 5
= 384 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 576 583
imp 584 89
imp 585 406
imp 586 89
imp 587 89
imp 569 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
= 112 59
imp 597 89
imp 596 598
imp 599 89
imp 600 89
imp 553 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
* 570 5
s 610
= 212 611
imp 612 89
all 613
imp 614 89
* 1 611
+ 616 127
= 17 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 554
imp 625 89
all 626
imp 627 89
* 214 491
s 629
= 160 630
imp 631 89
all 632
imp 633 89
v n16
* 1 630
+ 636 17
= 635 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 634 642
imp 643 89
s 484
* 645 491
s 646
= 7 647
imp 648 89
all 649
imp 650 89
* 1 647
+ 652 5
= 635 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 651 658
imp 659 89
imp 660 406
imp 661 89
imp 662 89
imp 644 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 668 89
all 669
imp 670 89
imp 671 436
imp 672 89
imp 673 89
imp 309 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 628 682
all 683
imp 684 89
imp 624 685
imp 686 89
imp 687 89
imp 345 688
imp 689 89
imp 690 89
all 691
imp 692 89
imp 693 89
all 694
imp 695 89
* 570 384
s 697
= 160 698
imp 699 89
all 700
imp 701 89
* 1 698
+ 703 17
= 367 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
s 554
* 712 384
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 367 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 727 406
imp 728 89
imp 729 89
imp 711 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
= 127 59
imp 739 89
imp 738 740
imp 741 89
imp 742 89
imp 696 743
imp 744 89
imp 745 89
all 746
imp 747 89
imp 748 89
all 749
imp 750 89
v n6
s 752
* 753 112
s 754
= 160 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 17
= 127 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
s 753
* 769 112
s 770
= 419 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 69
= 127 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
imp 784 89
imp 738 785
imp 786 89
imp 787 89
imp 768 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 793 89
all 794
= 212 211
imp 796 89
all 797
imp 798 89
spec 448 112 461
spec 92 234 461
mp 799 800 801
* 712 5
s 803
= 212 804
imp 805 89
all 806
imp 807 89
* 1 804
+ 809 127
= 17 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
= 7 384
imp 818 89
all 819
imp 820 89
* 214 635
s 822
= 160 823
imp 824 89
all 825
imp 826 89
v n17
* 1 823
+ 829 17
= 828 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 827 835
imp 836 89
s 491
* 838 635
s 839
= 7 840
imp 841 89
all 842
imp 843 89
* 1 840
+ 845 5
= 828 846
imp 847 89
all 848
imp 849 89
imp 850 89
imp 844 851
imp 852 89
imp 853 406
imp 854 89
imp 855 89
imp 837 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 436
imp 865 89
imp 866 89
imp 309 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 821 875
all 876
imp 877 89
imp 817 878
imp 879 89
imp 880 89
imp 345 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
* 712 367
s 890
= 160 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 17
= 374 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
imp 904 409
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 213 59
imp 913 89
imp 912 914
imp 915 89
imp 916 89
imp 889 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
* 385 5
s 926
= 212 927
imp 928 89
all 929
imp 930 89
* 1 927
+ 932 127
= 17 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 931 938
imp 939 89
= 7 367
imp 941 89
all 942
imp 943 89
* 214 828
s 945
= 160 946
imp 947 89
all 948
imp 949 89
v n18
* 1 946
+ 952 17
= 951 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 950 958
imp 959 89
s 635
* 961 828
s 962
= 7 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 5
= 951 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 976 406
imp 977 89
imp 978 89
imp 960 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 436
imp 988 89
imp 989 89
imp 309 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 944 998
all 999
imp 1000 89
imp 940 1001
imp 1002 89
imp 1003 89
imp 345 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
* 385 374
s 1013
= 160 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 17
= 501 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
s 367
* 1028 374
s 1029
= 7 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 5
= 501 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
imp 1043 406
imp 1044 89
imp 1045 89
imp 1027 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
= 752 59
imp 1055 89
imp 1054 1056
imp 1057 89
imp 1058 89
imp 1012 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
+ 214 1
= 1068 804
imp 1069 89
all 1070
imp 1071 89
+ 809 213
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 878
imp 1081 89
imp 1082 89
imp 345 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 213 70
imp 1092 89
imp 912 1093
imp 1094 89
imp 1095 89
imp 1091 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
spec 1065 5 461
spec 1099 1 461
= 213 338
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 336 1108
imp 1109 89
= 346 465
imp 1111 89
all 1112
imp 1113 89
+ 470 112
= 213 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1114 1120
imp 1121 89
= 479 302
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 300 1127
imp 1128 89
= 479 428
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 426 1134
imp 1135 89
imp 1136 89
imp 528 1137
imp 1138 89
imp 1139 89
imp 1129 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 483 1148
all 1149
imp 1150 89
imp 1122 1151
imp 1152 89
imp 1153 89
imp 1110 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
spec 694 112 461
* 51 112
s 1161
= 330 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 51
= 127 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
= 7 462
imp 1176 89
all 1177
imp 1178 89
* 234 752
s 1180
= 160 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 17
= 462 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
* 214 501
s 1195
= 160 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 17
= 484 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
s 374
* 1210 501
s 1211
= 7 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 5
= 484 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
imp 1225 406
imp 1226 89
imp 1227 89
imp 1209 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
* 420 752
s 1237
= 419 1238
imp 1239 89
all 1240
imp 1241 89
* 1 1238
+ 1243 69
= 462 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1242 1249
imp 1250 89
imp 1251 89
imp 1236 1252
imp 1253 89
imp 1254 89
imp 1194 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1179 1263
all 1264
imp 1265 89
imp 768 1266
imp 1267 89
imp 1268 89
imp 1175 1269
imp 1270 89
spec 1157 17 461
mp 1175 461 461
mp 768 461 461
= 7 463
imp 1275 89
all 1276
imp 1277 89
= 7 570
imp 1279 89
all 1280
imp 1281 89
* 234 462
s 1283
= 160 1284
imp 1285 89
all 1286
imp 1287 89
* 1 1284
+ 1289 17
= 479 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1288 1295
imp 1296 89
* 420 462
s 1298
= 419 1299
imp 1300 89
all 1301
imp 1302 89
* 1 1299
+ 1304 69
= 479 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
imp 1312 89
imp 528 1313
imp 1314 89
imp 1315 89
imp 1297 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1282 1324
spec 1325 1 461
+ 462 1
= 1327 463
imp 1328 89
all 1329
imp 1330 89
= 160 479
imp 1332 89
all 1333
imp 1334 89
+ 479 1
= 1336 5
imp 1337 89
all 1338
imp 1339 89
imp 1340 195
imp 1335 1341
= 346 17
imp 1343 89
all 1344
imp 1345 89
= 346 5
imp 1347 89
all 1348
imp 1349 89
imp 108 1350
imp 1346 1351
all 1352
spec 125 176 461
spec 1353 752 1354
spec 1342 753 1355
mp 1179 1356 461
spec 102 752 461
mp 1331 1357 1358
mp 1278 1326 1359
intro 1360
gen 1361
mp 1265 1274 1362
intro 1363
mp 1268 1273 1364
intro 1365
mp 1271 1272 1366
intro 1367
mp 1159 1160 1368
intro 1369
mp 696 461 1370
mp 738 461 461
= 1068 771
imp 1373 89
all 1374
imp 1375 89
+ 776 213
= 127 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1376 1382
imp 1383 89
+ 753 1
s 463
* 1386 127
s 1387
= 1385 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 752
= 213 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
= 7 1388
imp 1402 89
all 1403
imp 1404 89
+ 1393 5
= 213 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
= 213 1
imp 1413 1414
imp 1401 1415
s 570
* 1417 213
s 1418
= 160 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 17
= 752 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
= 7 1419
imp 1433 89
all 1434
imp 1435 89
+ 1424 5
= 752 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1436 1442
imp 1443 89
imp 1444 104
imp 1432 1445
all 1446
= 7 1181
imp 1448 89
all 1449
imp 1450 89
+ 1186 5
= 462 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1451 1457
imp 1458 89
imp 1459 104
imp 1194 1460
all 1461
all 1462
= 479 314
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 313 1468
imp 1469 89
imp 1470 104
imp 1129 1471
all 1472
all 1473
all 1474
spec 327 112 461
spec 1475 17 1476
spec 1463 214 1477
spec 1447 127 1478
spec 1416 59 1479
mp 1384 1480 461
mp 784 1481 461
mp 739 1372 1482
intro 1483
mp 742 1371 1484
intro 1485
mp 745 1103 1486
intro 1487
mp 1101 1102 1488
intro 1489
intro 1490
mp 784 461 461
intro 1492
intro 1493
mp 786 461 1494
intro 1495
dne 1496
mp 784 1491 1497
intro 1498
intro 1372
intro 1500
mp 786 461 1501
intro 1502
dne 1503
mp 738 1499 1504
intro 1505
mp 787 461 461
intro 1507
intro 1508
mp 789 461 1509
intro 1510
dne 1511
mp 787 1506 1512
intro 1513
intro 1274
intro 1515
mp 789 461 1516
intro 1517
dne 1518
mp 768 1514 1519
intro 1520
mp 790 1521 461
mp 1067 461 1522
intro 1523
gen 1524
mp 792 461 1525
intro 1526
dne 1527
mp 925 461 1528
intro 1529
gen 1530
mp 795 802 1531
intro 1532
dne 1533
intro 1534
mp 449 461 461
intro 1536
intro 1537
mp 451 461 1538
intro 1539
dne 1540
mp 449 1535 1541
intro 1542
mp 362 461 461
intro 1544
intro 1545
mp 451 461 1546
intro 1547
dne 1548
mp 362 1543 1549
intro 1550
mp 452 461 461
intro 1552
intro 1553
mp 454 461 1554
intro 1555
dne 1556
mp 452 1551 1557
intro 1558
mp 345 461 461
intro 1560
intro 1561
mp 454 461 1562
intro 1563
dne 1564
mp 345 1559 1565
intro 1566
mp 455 1567 461
mp 751 461 1568
intro 1569
gen 1570
mp 457 461 1571
intro 1572
dne 1573
mp 609 461 1574
intro 1575
gen 1576
mp 460 461 1577
intro 1578
dne 1579
intro 1580
gen 1581
gen 1582
gen 1583
gen 1584
gen 1585
intro 1586
* 296 1
+ 1588 5
= 1589 213
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 313 1594
imp 1595 89
+ 1588 17
= 1597 213
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 300 1602
imp 1603 89
* 211 213
s 1605
= 346 1606
imp 1607 89
all 1608
imp 1609 89
* 1606 1
+ 1611 112
= 1612 752
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
= 7 1606
imp 1620 89
all 1621
imp 1622 89
+ 1611 5
= 1624 752
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
= 17 1
imp 1631 1632
imp 1619 1633
* 214 752
s 1635
= 160 1636
imp 1637 89
all 1638
imp 1639 89
* 1636 1
+ 1641 17
= 1642 462
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1640 1647
imp 1648 89
= 7 1636
imp 1650 89
all 1651
imp 1652 89
+ 1641 5
= 1654 462
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 1661 104
imp 1649 1662
all 1663
= 240 479
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 238 1669
imp 1670 89
= 252 479
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 251 1676
imp 1677 89
imp 1678 104
imp 1671 1679
all 1680
all 1681
spec 264 127 461
spec 1682 266 1683
spec 1664 5 1684
spec 1634 1 1685
* 1 1606
+ 1687 5
= 752 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1623 1693
imp 1694 89
imp 1695 1631
* 159 752
s 1697
= 7 1698
imp 1699 89
all 1700
imp 1701 89
* 1 1698
+ 1703 5
= 462 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
* 1698 1
+ 1712 5
= 1713 462
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1702 1718
imp 1719 89
imp 1711 1720
all 1721
= 479 273
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 271 1727
imp 1728 89
= 282 479
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 271 1734
imp 1735 89
imp 1729 1736
all 1737
all 1738
spec 293 127 461
spec 1739 112 1740
spec 1722 17 1741
spec 1696 5 1742
mp 309 1743 461
mp 1604 1686 1744
spec 1696 1 1742
mp 321 1746 461
mp 1596 1745 1747
intro 1748
intro 1749
gen 1750
gen 1751
gen 1752
gen 1753
gen 1754
mp 328 1587 1755
intro 1756
mp 271 461 461
intro 1758
intro 1759
mp 279 461 1760
intro 1761
dne 1762
mp 271 461 1763
mp 277 461 461
intro 1765
intro 1766
mp 279 461 1767
intro 1768
dne 1769
spec 1599 1 461
* 296 5
+ 1772 17
= 1773 1
= 1 213
refl 127
law 1776
subst 1775 127 273 461 1777
= 1773 42
= 1588 301
spec 66 267 461
spec 1780 1 1781
refl 282
law 1783
subst 1779 281 272 1782 1784
subst 1774 273 127 1778 1785
mp 283 1771 1786
intro 1787
mp 1601 461 1788
intro 1789
gen 1790
mp 276 1770 1791
intro 1792
dne 1793
mp 286 1764 1794
intro 1795
intro 1796
gen 1797
gen 1798
gen 1799
gen 1800
mp 294 1757 1801
intro 1802
imp 224 89
all 1804
= 112 17
+ 219 17
= 220 1807
+ 1 127
+ 1 112
= 1809 1810
= 127 112
imp 1811 1812
+ 1 213
= 1814 13
= 213 5
imp 1815 1816
all 1817
spec 46 112 461
spec 1818 17 1819
spec 1813 219 1820
* 214 17
+ 1822 127
= 1823 1
= 752 1
* 214 1
+ 1826 112
+ 1822 112
= 1827 1828
= 1 5
= 1 17
= 8 112
imp 1832 89
all 1833
imp 1834 89
imp 1835 1632
imp 121 1836
spec 202 5 461
spec 1837 1 1838
= 346 214
imp 1840 89
all 1841
imp 1842 89
= 212 753
imp 1844 89
all 1845
imp 1846 89
* 214 5
+ 1848 112
= 1849 752
+ 1826 127
= 1851 752
imp 1852 187
imp 1850 1853
imp 1847 1854
= 1068 463
imp 1856 89
all 1857
imp 1858 89
* 753 5
+ 1860 127
= 1861 462
* 753 1
+ 1863 213
= 1864 462
imp 1865 187
imp 1862 1866
imp 1859 1867
all 1868
= 1385 570
imp 1870 89
all 1871
imp 1872 89
+ 464 213
= 1874 479
* 463 1
+ 1876 17
= 1877 479
imp 1878 187
imp 1875 1879
imp 1873 1880
all 1881
all 1882
= 212 712
imp 1884 89
all 1885
imp 1886 89
+ 610 112
= 1888 554
* 570 1
+ 1890 17
= 1891 554
imp 1892 187
imp 1889 1893
imp 1887 1894
all 1895
all 1896
all 1897
= 220 384
= 223 384
imp 1900 187
imp 1899 1901
imp 218 1902
all 1903
all 1904
all 1905
all 1906
spec 232 213 461
spec 1907 127 1908
spec 1898 17 1909
spec 1883 112 1910
spec 1869 1 1911
spec 1855 5 1912
mp 1843 1913 461
mp 224 1914 461
mp 221 1915 461
mp 108 1839 1916
= 1068 753
imp 1918 89
all 1919
imp 1920 89
= 1823 752
= 1827 752
imp 1923 1835
imp 1922 1924
imp 1921 1925
= 1385 463
imp 1927 89
all 1928
imp 1929 89
+ 1860 213
= 1931 462
+ 1863 127
= 1933 462
imp 1934 187
imp 1932 1935
imp 1930 1936
all 1937
+ 463 1
= 1939 570
imp 1940 89
all 1941
imp 1942 89
+ 464 752
= 1944 479
imp 1945 1879
imp 1943 1946
all 1947
all 1948
spec 1898 112 1909
spec 1949 17 1950
spec 1938 5 1951
spec 1926 1 1952
mp 218 1953 461
mp 221 1954 461
mp 224 1955 461
mp 187 1917 1956
refl 5
law 1958
subst 1831 5 1 1957 1959
refl 1
law 1961
subst 1830 1 5 1960 1962
refl 1807
law 1964
subst 1829 5 1 1963 1965
= 1 1849
refl 223
law 1968
subst 1967 223 213 461 1969
subst 1825 223 1807 1966 1970
subst 1824 213 1807 1971 461
mp 1808 1821 1972
mp 1806 461 1973
intro 1974
gen 1975
mp 1805 461 1976
intro 1977
dne 1978
mp 37 461 1979
intro 1980
gen 1981
mp 243 461 1982
intro 1983
dne 1984
intro 1985
mp 256 461 461
intro 1987
intro 1988
mp 258 461 1989
intro 1990
dne 1991
mp 256 1986 1992
intro 1993
mp 251 461 461
intro 1995
intro 1996
mp 258 461 1997
intro 1998
dne 1999
mp 251 1994 2000
intro 2001
mp 259 2002 461
intro 2003
mp 244 461 461
intro 2005
intro 2006
mp 246 461 2007
intro 2008
dne 2009
mp 244 2004 2010
intro 2011
mp 238 461 461
intro 2013
intro 2014
mp 246 461 2015
intro 2016
dne 2017
mp 238 2012 2018
intro 2019
mp 247 2020 461
intro 2021
intro 2022
gen 2023
gen 2024
gen 2025
gen 2026
mp 265 1803 2027
intro 2028
s 1823
+ 2030 1
= 2031 1823
imp 2032 89
all 2033
imp 2034 89
spec 172 220 461
+ 1849 1
= 2037 1823
imp 2038 89
all 2039
imp 2040 89
= 2031 1849
imp 2042 89
all 2043
imp 2044 89
+ 754 213
s 2046
+ 2047 1
* 753 17
+ 2049 127
= 2048 2050
imp 2051 89
all 2052
imp 2053 89
+ 2050 1
= 2055 5
imp 2056 89
all 2057
imp 2058 89
= 2048 5
imp 2060 89
all 2061
imp 2062 89
imp 2059 2063
imp 2054 2064
* 463 127
+ 2066 752
s 2067
+ 2068 1
= 2069 17
imp 2070 89
all 2071
imp 2072 89
= 2069 5
imp 2074 89
all 2075
imp 2076 89
imp 108 2077
imp 2073 2078
all 2079
s 220
spec 125 2081 461
spec 2080 223 2082
spec 2065 220 2083
+ 1822 214
+ 2085 1
= 2086 1849
imp 2087 89
all 2088
imp 2089 89
= 2031 2085
imp 2091 89
all 2092
imp 2093 89
+ 754 753
= 2048 2095
imp 2096 89
all 2097
imp 2098 89
+ 2095 1
= 2100 5
imp 2101 89
all 2102
imp 2103 89
imp 2104 2063
imp 2099 2105
+ 219 211
spec 2080 2107 2082
spec 2106 223 2108
+ 1822 211
+ 2110 1
= 2111 2085
imp 2112 89
all 2113
imp 2114 89
= 2031 2110
imp 2116 89
all 2117
imp 2118 89
+ 754 214
= 2048 2120
imp 2121 89
all 2122
imp 2123 89
+ 2120 1
= 2125 5
imp 2126 89
all 2127
imp 2128 89
imp 2129 2063
imp 2124 2130
+ 219 234
spec 2080 2132 2082
spec 2131 2107 2133
= 2081 2132
= 2030 1
imp 2136 2063
spec 110 2081 461
spec 2137 2132 2138
= 1 2110
addS 219 112
law 2141
refl 2132
law 2143
subst 2140 2132 2081 2142 2144
mp 2135 2139 2145
mp 2119 2134 2146
+ 1822 1
= 2148 1822
imp 2149 89
all 2150
imp 2151 89
+ 754 1
= 2153 754
imp 2154 89
all 2155
imp 2156 89
= 1068 5
imp 2158 89
all 2159
imp 2160 89
+ 754 5
= 2125 2162
imp 2163 89
all 2164
imp 2165 89
imp 2161 2166
imp 2157 2167
+ 2066 1
= 2169 2066
imp 2170 89
all 2171
imp 2172 89
+ 2066 17
+ 2174 1
+ 2066 5
= 2175 2176
imp 2177 89
all 2178
imp 2179 89
imp 108 2180
imp 2173 2181
all 2182
* 570 213
+ 2184 1
= 2185 112
imp 2186 89
all 2187
imp 2188 89
+ 2184 17
+ 2190 1
= 2191 135
imp 2192 89
all 2193
imp 2194 89
imp 108 2195
imp 2189 2196
all 2197
all 2198
spec 144 219 461
spec 2199 219 2200
spec 2183 234 2201
spec 2168 211 2202
spec 92 219 461
mp 2152 2203 2204
mp 218 2205 461
mp 2115 2147 2206
mp 2094 2109 2207
+ 1848 1
= 2209 1849
imp 2210 89
all 2211
imp 2212 89
= 2086 1848
imp 2214 89
all 2215
imp 2216 89
= 2100 2049
imp 2218 89
all 2219
imp 2220 89
+ 2049 1
= 2222 5
imp 2223 89
all 2224
imp 2225 89
imp 2226 2104
imp 2221 2227
+ 2066 463
+ 2229 1
= 2230 17
imp 2231 89
all 2232
imp 2233 89
= 2230 5
imp 2235 89
all 2236
imp 2237 89
imp 108 2238
imp 2234 2239
all 2240
spec 125 2107 461
spec 2241 222 2242
spec 2228 223 2243
* 214 159
+ 2245 1
= 2246 1848
imp 2247 89
all 2248
imp 2249 89
= 2086 2245
imp 2251 89
all 2252
imp 2253 89
* 753 234
= 2100 2255
imp 2256 89
all 2257
imp 2258 89
+ 2255 1
= 2260 5
imp 2261 89
all 2262
imp 2263 89
imp 2264 2104
imp 2259 2265
* 211 6
spec 2241 2267 2242
spec 2266 222 2268
= 2107 2267
= 2085 1
imp 2271 2104
spec 110 2107 461
spec 2272 2267 2273
= 1 2245
mulS 211 5
law 2276
refl 2267
law 2278
subst 2275 2267 2107 2277 2279
mp 2270 2274 2280
mp 2254 2269 2281
= 1068 214
imp 2283 89
all 2284
imp 2285 89
= 1385 753
imp 2287 89
all 2288
imp 2289 89
= 2260 1860
imp 2291 89
all 2292
imp 2293 89
imp 1350 2294
imp 2290 2295
= 1939 463
imp 2297 89
all 2298
imp 2299 89
* 463 17
+ 2301 1
= 2302 464
imp 2303 89
all 2304
imp 2305 89
imp 108 2306
imp 2300 2307
all 2308
+ 570 1
= 2310 112
imp 2311 89
all 2312
imp 2313 89
* 570 17
+ 2315 1
= 2316 148
imp 2317 89
all 2318
imp 2319 89
imp 108 2320
imp 2314 2321
all 2322
all 2323
spec 157 211 461
spec 2324 211 2325
spec 2309 6 2326
spec 2296 1 2327
spec 92 211 461
mp 2286 2328 2329
mp 195 2330 461
mp 2250 2282 2331
mp 2217 2244 2332
= 223 223
spec 2211 17 461
mp 2334 2335 1969
intro 2336
mp 2213 2333 2337
mp 2090 2208 2338
mp 2045 2084 2339
= 223 220
= 1849 1
imp 2342 2059
spec 110 223 461
spec 2343 220 2344
= 1 1823
refl 220
law 2347
subst 2346 220 213 461 2348
subst 2342 213 220 2349 461
mp 2341 2345 2350
mp 2041 2340 2351
mp 2035 2036 2352
intro 2353
imp 187 89
spec 209 1 461
spec 208 5 2356
mp 2355 2357 461
mp 195 2354 2358
intro 2359
dne 2360
intro 2361
intro 2362
intro 2363
gen 2364
gen 2365
gen 2366
gen 2367
gen 2368
gen 2369
mp 233 2029 2370
intro 2371
imp 1830 89
spec 198 1 461
spec 197 5 2374
imp 121 89
imp 2376 1835
spec 189 5 461
spec 2377 1 2378
mp 183 2379 461
mp 187 2375 2380
imp 1632 121
spec 110 5 461
spec 2382 1 2383
subst 1830 1 5 461 1962
mp 104 2384 2385
mp 108 461 2386
intro 2387
mp 2373 2381 2388
intro 2389
gen 2390
gen 2391
mp 210 2372 2392
intro 2393
= 160 17
imp 2395 89
all 2396
imp 2397 89
spec 172 5 461
= 212 17
imp 2400 89
all 2401
imp 2402 89
= 212 5
imp 2404 89
all 2405
imp 2406 89
imp 108 2407
imp 2403 2408
all 2409
spec 125 6 461
spec 2410 1 2411
spec 1352 5 2412
imp 1632 89
imp 2414 1350
imp 121 2415
spec 198 5 461
spec 2416 1 2417
mp 108 2418 461
mp 191 2419 461
mp 195 2413 2420
mp 187 2421 461
mp 2398 2399 2422
intro 2423
dne 2424
intro 2425
intro 2426
gen 2427
gen 2428
mp 203 2394 2429
intro 2430
spec 181 1 461
mp 175 2432 461
= 212 112
imp 2434 89
all 2435
imp 2436 89
spec 2435 1 461
+ 211 5
= 2439 1
= 1 112
= 1 133
refl 135
law 2443
subst 2442 135 17 461 2444
refl 17
law 2446
subst 2441 17 135 2445 2447
= 2439 128
subst 1831 5 176 461 1959
+ 51 1810
+ 112 176
+ 127 6
= 1 2453
= 2453 1
+ 51 1
+ 112 2456
+ 51 5
+ 127 2458
= 2459 1
+ 51 113
+ 127 5
+ 51 2462
= 2463 2456
= 128 1809
spec 15 112 461
spec 2465 1 2466
refl 2461
law 2468
subst 2464 113 1810 2467 2469
+ 127 2456
+ 51 128
= 2471 2472
+ 213 8
+ 213 1
+ 5 2475
= 2474 2476
all 2477
spec 34 112 461
spec 2478 51 2479
spec 2473 1 2480
subst 2460 2461 2451 2470 2481
= 2453 128
= 6 1
+ 1 51
spec 15 1 461
spec 14 51 2486
+ 5 51
= 1 2488
= 2488 1
+ 1 0
s 2491
+ 5 0
s 2493
= 2494 176
add0 1
law 2496
refl 2492
law 2498
subst 2495 2491 1 2497 2499
addS 1 0
law 2501
subst 2490 2492 176 2500 2502
refl 2485
law 2504
subst 2489 2485 176 2503 2505
subst 2484 2485 2456 2487 2506
refl 2452
law 2508
subst 2483 176 2456 2507 2509
subst 2455 2457 2451 2482 2510
subst 2454 2452 2451 2511 2509
+ 51 112
+ 2513 1
+ 51 127
+ 2515 5
= 2516 1
+ 2515 1
= 2518 2472
+ 2458 1
+ 51 8
= 2520 2521
all 2522
spec 23 51 461
spec 2523 112 2524
spec 2519 1 2525
subst 2517 2461 2451 2470 2526
= 2439 13
= 211 1
+ 112 51
spec 2465 51 2466
+ 127 51
= 1 2532
= 2532 1
+ 112 0
s 2535
+ 127 0
s 2537
= 2538 176
add0 112
law 2540
refl 2536
law 2542
subst 2539 2535 112 2541 2543
addS 112 0
law 2545
subst 2534 2536 234 2544 2546
refl 2530
law 2548
subst 2533 2530 234 2547 2549
subst 2529 2530 2513 2531 2550
refl 346
law 2552
subst 2528 234 2513 2551 2553
subst 2440 2514 2451 2527 2554
subst 2440 2451 2452 2512 2555
subst 2449 176 5 2450 2556
subst 2440 135 17 2448 2557
mp 1343 2438 2558
intro 2559
mp 2437 461 2560
intro 2561
gen 2562
mp 179 2433 2563
intro 2564
dne 2565
mp 1346 461 2566
intro 2567
= 112 1
= 112 113
subst 1830 1 0 461 1962
= 1 2535
+ 17 0
add0 17
law 2574
refl 2573
law 2576
subst 2572 2573 17 2575 2577
subst 2570 0 1 2571 2578
subst 2569 25 5 461 2579
mp 37 461 2580
intro 2581
dne 2582
mp 1346 461 2583
intro 2584
mp 175 2568 2585
intro 2586
dne 2587
mp 1346 461 2588
intro 2589
gen 2590
mp 107 461 2591
intro 2592
dne 2593
intro 2594
intro 2595
gen 2596
gen 2597
mp 199 2431 2598
intro 2599
imp 195 89
= 8 159
imp 2602 89
all 2603
imp 2604 89
imp 2601 2605
all 2606
imp 189 2607
all 2608
imp 97 89
= 8 0
imp 2611 89
all 2612
imp 2613 89
imp 2610 2614
all 2615
ind 189
spec 97 1 461
mp 97 461 2618
intro 2619
dne 2620
intro 2621
gen 2622
mp 2616 2617 2623
= 25 234
imp 2625 89
all 2626
imp 2627 89
= 8 211
imp 2629 89
all 2630
imp 2631 89
spec 166 1 461
spec 165 17 2633
= 128 5
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
= 8 127
imp 2640 89
all 2641
imp 2642 89
imp 2639 2643
spec 2644 1 461
= 212 6
imp 2646 89
all 2647
imp 2648 89
imp 2638 2649
spec 166 17 461
spec 2650 1 2651
mp 121 2652 461
subst 2407 176 5 2450 2653
mp 1346 461 2654
intro 2655
mp 2376 2645 2656
mp 1835 2634 2657
subst 2632 176 5 2450 2658
mp 2628 461 2659
intro 2660
gen 2661
mp 179 2433 2662
intro 2663
dne 2664
mp 2605 461 2665
intro 2666
= 8 234
imp 2668 89
all 2669
imp 2670 89
spec 97 6 461
subst 2671 0 1 2571 2672
mp 2605 461 2673
intro 2674
mp 175 2667 2675
intro 2676
dne 2677
intro 2678
gen 2679
intro 2680
gen 2681
mp 2609 2624 2682
mp 190 2600 2683
intro 2684
= 176 0
imp 2686 89
= 6 176
imp 2688 89
all 2689
imp 2690 89
imp 2687 2691
imp 181 2692
all 2693
= 0 0
imp 2695 89
= 0 176
imp 2697 89
all 2698
imp 2699 89
imp 2696 2700
ind 181
refl 0
law 2703
mp 2695 461 2704
intro 2705
dne 2706
intro 2707
mp 2701 2702 2708
= 176 176
spec 2689 1 461
refl 176
law 2712
mp 2710 2711 2713
intro 2714
intro 2715
intro 2716
gen 2717
mp 2694 2709 2718
mp 182 2685 2719
intro 2720
nz 1
law 2722
+ 5 176
= 2724 2493
+ 1 6
= 2726 2491
= 6 0
imp 2727 2728
+ 1 159
= 2730 13
= 159 5
imp 2731 2732
all 2733
spec 46 176 461
spec 2734 0 2735
spec 2729 5 2736
+ 17 6
= 2738 1
+ 159 5
= 2740 1
= 1 2573
add0 5
law 2743
refl 2493
law 2745
subst 2742 2493 5 2744 2746
subst 2741 5 2493 2747 461
+ 51 13
= 1 2740
+ 51 17
+ 2751 5
= 2752 1
+ 51 18
= 2754 2456
= 25 42
spec 15 5 461
spec 2756 1 2757
refl 2521
law 2759
subst 2755 8 13 2758 2760
+ 2751 1
+ 51 25
= 2762 2763
spec 2523 5 2524
spec 2764 1 2765
subst 2753 2521 2749 2761 2766
= 2740 13
= 159 1
spec 2756 51 2757
+ 17 51
= 1 2771
= 2771 1
s 2573
= 2774 176
refl 2494
law 2776
subst 2775 2493 5 2744 2777
addS 5 0
law 2779
subst 2773 2494 6 2778 2780
refl 2488
law 2782
subst 2772 2488 6 2781 2783
subst 2769 2488 2458 2770 2784
refl 7
law 2786
subst 2768 6 2458 2785 2787
subst 2741 2520 2749 2767 2788
subst 2750 7 2749 2789 2787
+ 5 2456
+ 17 2458
= 2792 1
+ 17 2456
= 2794 2763
+ 112 8
+ 5 113
= 2796 2797
all 2798
spec 34 5 461
spec 2799 51 2800
spec 2795 1 2801
subst 2793 2521 2749 2761 2802
= 2738 25
refl 2724
law 2805
subst 2804 176 2456 2507 2806
subst 2739 2791 2749 2803 2807
subst 2739 2749 7 2790 2808
subst 2739 7 2493 2748 2809
mp 2725 2737 2810
mp 2686 2723 2811
mp 89 461 2812
intro 2813
gen 2814
mp 170 461 2815
intro 2816
dne 2817
intro 2818
gen 2819
mp 173 2721 2820
intro 2821
= 346 159
imp 2823 89
all 2824
imp 2825 89
spec 2824 1 461
+ 234 5
= 2828 176
= 1 135
refl 25
law 2831
subst 2830 25 5 461 2832
subst 1831 5 25 2833 1959
= 2828 1
+ 51 42
s 25
s 135
= 1 2838
= 2838 1
+ 42 51
+ 5 112
+ 2842 51
= 2843 1
+ 1 2751
= 2791 2521
spec 34 1 461
spec 33 51 2847
spec 2846 17 2848
+ 1 2771
+ 5 2530
= 2851 8
= 113 1810
spec 15 17 461
spec 2853 51 2854
refl 2850
law 2856
subst 2852 2771 2751 2855 2857
+ 2842 1
= 2859 2797
spec 23 1 461
spec 22 17 2861
spec 2860 51 2862
subst 2844 2850 2845 2858 2863
subst 2844 2845 2836 2849 2864
s 42
= 1 2843
+ 42 0
s 2868
+ 2842 0
s 2870
= 2871 176
add0 42
law 2873
refl 2869
law 2875
subst 2872 2868 42 2874 2876
addS 42 0
law 2878
subst 2844 2869 2866 2877 2879
refl 2841
law 2881
subst 2867 2841 2866 2880 2882
= 2838 176
spec 2853 1 2854
refl 2837
law 2886
subst 2884 25 42 2885 2887
subst 2840 2866 2841 2883 2888
subst 2840 2841 2836 2865 2889
subst 2839 2837 2836 2890 2887
+ 2513 5
= 2892 1
+ 51 135
= 2894 2456
refl 2763
law 2896
subst 2895 25 42 2885 2897
= 2514 2461
spec 2523 17 2524
spec 2899 1 2900
subst 2893 2763 2836 2898 2901
= 2828 13
= 234 1
= 1 2530
= 2530 1
= 2536 176
refl 2774
law 2908
subst 2907 2573 17 2575 2909
addS 17 0
law 2911
subst 2906 2774 159 2910 2912
refl 2771
law 2914
subst 2905 2771 159 2913 2915
subst 2904 2771 2751 2855 2916
refl 160
law 2918
subst 2903 159 2751 2917 2919
subst 2835 2762 2836 2902 2920
subst 2835 2836 2837 2891 2921
subst 2829 25 5 2834 2922
mp 161 2827 2923
intro 2924
mp 2826 461 2925
intro 2926
gen 2927
mp 107 461 2928
intro 2929
dne 2930
intro 2931
gen 2932
gen 2933
mp 167 2822 2934
intro 2935
* 213 112
+ 2937 1
= 2938 146
imp 2939 89
all 2940
imp 2941 89
* 752 127
+ 2943 1
= 2944 2937
imp 2945 89
all 2946
imp 2947 89
* 5 112
* 127 1
+ 2949 2950
+ 2937 2951
= 2952 146
spec 2946 2951 461
* 17 127
+ 2955 64
+ 2943 2956
* 1 112
= 2957 2958
+ 213 5
+ 752 17
= 1 2961
refl 2960
law 2963
subst 2962 2960 127 461 2964
subst 1775 127 2960 2965 1777
* 2961 5
+ 2955 2967
+ 2943 2968
* 2961 1
= 2969 2970
= 1 2462
refl 113
law 2973
subst 2972 113 17 461 2974
subst 2441 17 113 2975 2447
= 2969 1
* 1 213
* 112 213
+ 2949 2979
+ 2978 2980
+ 64 2981
* 2960 113
* 2961 2462
= 1 2984
= 2984 1
+ 5 213
* 2987 1810
+ 17 752
+ 5 127
* 2989 2990
= 2991 1
+ 64 2949
+ 2978 2979
+ 2993 2994
* 5 17
+ 2996 2955
* 5 752
* 127 752
+ 2998 2999
+ 2997 3000
= 3001 1
+ 2949 2994
+ 64 3003
+ 2955 3000
+ 2996 3005
+ 2996 1
= 3006 3007
+ 2998 1
+ 2955 3009
+ 2955 1
+ 2998 3011
= 3010 3012
+ 2979 8
+ 2979 1
+ 5 3015
= 3014 3016
all 3017
spec 34 2949 461
spec 3018 2978 3019
spec 3013 2979 3020
refl 3004
law 3022
subst 3008 3003 2981 3021 3023
+ 2997 1
+ 2996 3011
= 3025 3026
* 17 112
+ 3028 5
+ 3029 1
+ 3028 8
= 3030 3031
all 3032
spec 23 64 461
spec 3033 2949 3034
spec 3027 2994 3035
subst 3002 3004 2982 3024 3036
* 5 1810
* 213 1810
+ 3038 3039
* 17 2990
* 752 2990
+ 3041 3042
= 3043 1
+ 2993 3039
+ 2997 3042
= 3046 3025
= 3042 1
* 213 1
+ 3049 2937
* 752 5
+ 3051 2943
= 3052 1
+ 2978 2937
+ 2998 2943
= 3055 3009
* 752 1
* 1 752
= 3057 3058
spec 66 213 461
spec 3059 112 3060
refl 3054
law 3062
subst 3056 2937 2979 3061 3063
+ 1 2943
= 3052 3065
spec 3059 1 3060
refl 3050
law 3068
subst 3066 3049 2978 3067 3069
subst 3053 3054 2994 3064 3070
* 752 8
+ 3051 3057
= 3072 3073
* 462 8
* 462 5
* 462 1
+ 3076 3077
= 3075 3078
all 3079
spec 74 213 461
spec 3080 1 3081
spec 3074 112 3082
subst 3048 3050 2994 3071 3083
refl 3045
law 3085
subst 3047 3039 2994 3084 3086
+ 1 3042
= 3043 3088
= 3041 1
+ 59 2949
+ 69 2955
+ 1 2955
= 3092 3093
* 1 17
= 70 3095
spec 66 5 461
spec 3096 1 3097
refl 3091
law 3099
subst 3094 59 64 3098 3100
* 112 8
* 112 1
+ 148 3103
= 3102 3104
all 3105
spec 74 5 461
spec 3106 1 3107
spec 72 112 3108
subst 3090 3091 2993 3101 3109
refl 3040
law 3111
subst 3089 3038 2993 3110 3112
subst 3044 3045 2995 3087 3113
* 2989 1
+ 70 3057
= 3115 3116
* 135 1
+ 3103 59
= 3118 3119
all 3120
spec 80 5 461
spec 3121 213 3122
spec 3117 1810 3123
subst 2992 3040 2995 3114 3124
subst 2992 2995 2982 3037 3125
* 2987 113
* 2989 2462
= 3128 3115
refl 3127
law 3130
subst 3129 113 1810 2467 3131
* 1 2462
= 2984 3133
+ 752 1
+ 1 752
= 3135 3136
spec 15 213 461
spec 3137 5 3138
refl 2983
law 3140
subst 3134 2960 2987 3139 3141
subst 2986 3127 2988 3132 3142
subst 2986 2988 2982 3126 3143
subst 2985 2983 2982 3144 3141
+ 2978 2949
+ 64 3146
+ 2979 3147
+ 2998 2955
+ 2996 3149
+ 2999 3150
= 3151 1
+ 2979 3146
+ 64 3153
+ 2999 3149
+ 2996 3155
= 3156 3007
= 3155 1
+ 2979 2949
+ 2978 3159
+ 2999 2955
+ 2998 3161
= 3162 3009
+ 2999 1
+ 1 2999
= 3164 3165
spec 15 2979 461
spec 3166 2949 3167
refl 3160
law 3169
subst 3163 3159 2980 3168 3170
+ 2999 3009
+ 2998 3164
= 3172 3173
* 213 462
+ 3175 8
+ 3175 1
+ 5 3177
= 3176 3178
all 3179
spec 34 2979 461
spec 3180 2978 3181
spec 3174 2949 3182
subst 3158 3160 2981 3171 3183
refl 3154
law 3185
subst 3157 3153 2981 3184 3186
+ 2999 3007
+ 2996 3164
= 3188 3189
spec 3180 64 3181
spec 3190 3146 3191
subst 3152 3154 2982 3187 3192
* 2960 1
+ 2949 3194
+ 2979 3195
+ 2999 2968
= 3197 3164
= 2968 1
+ 64 2978
+ 2949 3200
+ 2996 2998
+ 2955 3202
= 3203 1
+ 2949 2978
+ 64 3205
+ 2955 2998
+ 2996 3207
= 3208 3007
= 3011 3093
spec 15 2949 461
spec 3210 2978 3211
refl 3206
law 3213
subst 3209 3205 3146 3212 3214
+ 2955 3007
= 3216 3026
spec 3018 64 3019
spec 3217 2978 3218
subst 3204 3206 3147 3215 3219
= 2968 3011
= 2967 1
* 2987 1
* 2989 5
= 3224 1
+ 59 3049
+ 69 3051
= 3227 1
+ 64 3049
+ 2996 3051
= 3230 3007
refl 3229
law 3232
subst 3231 3049 2978 3067 3233
+ 1 3051
= 3227 3235
refl 3226
law 3237
subst 3236 59 64 3098 3238
subst 3228 3229 3200 3234 3239
spec 3117 1 3123
subst 3225 3226 3200 3240 3241
= 2967 64
refl 3194
law 3244
subst 3243 2960 2987 3139 3245
subst 3222 3223 3200 3242 3246
refl 3195
law 3248
subst 3221 3194 3200 3247 3249
subst 3199 3201 3147 3220 3250
refl 3196
law 3252
subst 3198 3195 3147 3251 3253
+ 1 2968
= 2969 3255
+ 2937 3195
refl 3257
law 3258
subst 3256 2937 2979 3061 3259
subst 2977 3196 3148 3254 3260
subst 2977 3148 2982 3193 3261
subst 2977 2982 2983 3145 3262
subst 2971 113 17 2976 3263
subst 2959 2960 127 2966 3264
mp 2953 2954 3265
intro 3266
mp 2948 461 3267
intro 3268
gen 3269
mp 116 461 3270
intro 3271
dne 3272
mp 2942 461 3273
intro 3274
gen 3275
mp 131 461 3276
intro 3277
dne 3278
intro 3279
intro 3280
gen 3281
gen 3282
gen 3283
gen 3284
mp 158 2936 3285
intro 3286
+ 213 112
+ 3288 1
= 3289 133
imp 3290 89
all 3291
imp 3292 89
+ 752 127
+ 3294 1
= 3295 3288
imp 3296 89
all 3297
imp 3298 89
+ 3288 8
= 3300 133
spec 3297 8 461
+ 3294 18
= 3303 1810
+ 2961 1
= 3303 3305
= 3303 1
+ 112 213
+ 5 3308
+ 1 3309
+ 2960 113
+ 2961 2462
= 1 3312
= 3312 1
+ 2987 1810
+ 2989 2990
= 3316 1
+ 1 3308
+ 5 3318
spec 2799 1 2800
spec 32 3308 3320
+ 213 1810
+ 5 3322
+ 752 2990
+ 17 3324
= 3325 25
= 3324 1
+ 1 3288
+ 5 3294
= 3329 8
spec 3137 112 3138
refl 3328
law 3332
subst 3330 3288 3308 3331 3333
+ 752 8
+ 5 3135
= 3335 3336
+ 462 8
+ 5 1327
= 3338 3339
all 3340
spec 34 213 461
spec 3341 1 3342
spec 3337 112 3343
subst 3327 3328 3318 3334 3344
refl 3323
law 3346
subst 3326 3322 3318 3345 3347
+ 2989 1
+ 17 3135
= 3349 3350
+ 135 1
= 3352 2796
all 3353
spec 23 5 461
spec 3354 213 3355
spec 3351 1810 3356
subst 3317 3323 3319 3348 3357
subst 3317 3319 3310 3321 3358
+ 2987 113
+ 2989 2462
= 3361 3349
refl 3360
law 3363
subst 3362 113 1810 2467 3364
+ 1 2462
= 3312 3366
refl 3311
law 3368
subst 3367 2960 2987 3139 3369
subst 3314 3360 3315 3365 3370
subst 3314 3315 3310 3359 3371
subst 3313 3311 3310 3372 3369
+ 3308 13
+ 127 752
+ 3375 401
= 3376 1
+ 1 2987
+ 112 3378
+ 5 2989
+ 127 3380
= 3381 1
+ 112 2987
+ 1 3383
+ 127 2989
+ 5 3385
= 3386 8
+ 127 25
+ 17 128
= 3388 3389
spec 2478 5 2479
spec 3390 213 3391
refl 3384
law 3393
subst 3387 3383 3309 3392 3394
+ 127 8
+ 5 128
= 3396 3397
spec 2478 1 2479
spec 3398 2987 3399
subst 3382 3384 3310 3395 3400
+ 213 13
+ 112 3402
+ 752 401
+ 127 3404
= 3405 128
= 3404 1
+ 1 2960
+ 5 2961
= 3409 8
refl 3408
law 3411
subst 3410 2960 2987 3139 3412
spec 3337 5 3343
subst 3407 3408 3378 3413 3414
refl 3403
law 3416
subst 3406 3402 3378 3415 3417
+ 3375 1
+ 127 3135
= 3419 3420
+ 2960 1
= 3422 2474
all 3423
spec 23 112 461
spec 3424 213 3425
spec 3421 13 3426
subst 3377 3403 3379 3418 3427
subst 3377 3379 3310 3401 3428
+ 3308 8
+ 3375 18
= 3431 3419
refl 3430
law 3433
subst 3432 8 13 2758 3434
+ 1 18
= 3303 3436
refl 3300
law 3438
subst 3437 3288 3308 3331 3439
subst 3307 3430 3374 3435 3440
subst 3307 3374 3310 3429 3441
subst 3307 3310 3311 3373 3442
subst 3306 113 17 2976 3443
subst 3304 2960 127 2966 3444
mp 3301 3302 3445
intro 3446
mp 3299 461 3447
intro 3448
gen 3449
mp 116 461 3450
intro 3451
dne 3452
mp 3293 461 3453
intro 3454
gen 3455
mp 131 461 3456
intro 3457
dne 3458
intro 3459
intro 3460
gen 3461
gen 3462
gen 3463
gen 3464
mp 145 3287 3465
intro 3466
= 128 17
imp 3468 89
all 3469
imp 3470 89
= 2475 112
imp 3472 89
all 3473
imp 3474 89
= 3396 17
spec 3473 8 461
+ 213 18
= 3478 1
= 3478 13
= 1 127
+ 213 17
= 1 3482
refl 2462
law 3484
subst 3483 2462 112 461 3485
refl 112
law 3487
subst 3481 112 2462 3486 3488
+ 1 2990
+ 2462 1
+ 3482 5
= 1 3492
= 3492 1
+ 2990 1
+ 17 213
+ 3496 5
= 3497 1
+ 5 1809
spec 32 127 3320
+ 17 2960
= 3501 25
= 2475 1814
spec 15 127 461
spec 3503 1 3504
refl 3397
law 3506
subst 3502 128 1809 3505 3507
+ 3496 1
+ 17 2475
= 3509 3510
spec 3354 127 3355
spec 3511 1 3512
subst 3498 3397 3499 3508 3513
subst 3498 3499 3490 3500 3514
= 3492 13
spec 3503 5 3504
refl 3491
law 3518
subst 3516 2462 2990 3517 3519
subst 3494 3495 3490 3515 3520
subst 3493 3491 3490 3521 3519
+ 127 13
+ 213 401
= 3524 1
+ 5 3482
= 3526 8
refl 3366
law 3528
subst 3527 2462 2990 3517 3529
all 3337
spec 34 127 461
spec 3531 1 3532
spec 2477 5 3533
subst 3525 3366 3490 3530 3534
= 3478 2475
refl 3396
law 3537
subst 3536 8 13 2758 3538
subst 3479 3523 3490 3535 3539
subst 3479 3490 3491 3522 3540
subst 3480 2462 112 3489 3541
subst 3479 113 17 2976 3542
mp 3476 3477 3543
intro 3544
mp 3475 461 3545
intro 3546
gen 3547
mp 116 461 3548
intro 3549
dne 3550
mp 3471 461 3551
intro 3552
gen 3553
mp 116 461 3554
intro 3555
dne 3556
intro 3557
intro 3558
gen 3559
gen 3560
gen 3561
mp 126 3467 3562
intro 3563
= 2493 1
spec 106 0 461
= 2573 1
subst 3567 5 1 461 2744
mp 3565 3566 3568
intro 3569
intro 3570
gen 3571
gen 3572
mp 111 3564 3573
intro 3574
= 2485 176
spec 100 51 461
= 1 6
subst 3578 176 2456 2507 2713
subst 2490 2456 176 3579 2487
mp 3576 3577 3580
intro 3581
gen 3582
mp 103 3575 3583
intro 3584
spec 95 1 461
spec 3 1 461
mp 3 3586 3587
intro 3588
gen 3589
mp 98 3585 3590
intro 3591
= 2491 1
spec 90 0 461
mp 3593 3594 2497
intro 3595
gen 3596
mp 93 3592 3597
intro 3598
* 69 176
* 5 176
* 17 3601
= 3600 3602
imp 84 3603
all 3604
* 59 0
* 1 0
* 5 3607
= 3606 3608
ind 84
* 69 0
= 3611 1
= 0 1
* 5 0
* 17 0
= 3615 70
= 1 3614
mul0 1
law 3618
refl 3607
law 3620
subst 3617 3607 0 3619 3621
refl 3614
law 3623
subst 3616 0 3607 3622 3624
= 1 3615
mul0 5
law 3627
subst 3626 3614 0 3628 3624
subst 3613 3614 3608 3625 3629
mul0 59
law 3631
subst 3612 0 3608 3630 3632
mp 3609 3610 3633
* 112 17
* 3635 6
= 3636 1
+ 82 69
* 3635 5
+ 3639 3635
= 3640 1
+ 83 69
* 112 69
+ 3643 3635
= 3644 1
+ 59 5
* 17 3646
+ 69 17
* 112 3648
= 3649 3103
* 17 6
= 1 3651
mulS 5 1
law 3653
refl 3601
law 3655
subst 3652 3601 3646 3654 3656
refl 3647
law 3658
subst 3650 3646 3601 3657 3659
= 1 3649
+ 69 1
* 112 3662
+ 3643 3103
= 3663 3664
* 127 8
* 127 5
+ 3667 2950
= 3666 3668
all 3669
spec 74 17 461
spec 3670 59 3671
spec 3665 5 3672
subst 3661 3647 3642 3673 3659
subst 3645 3647 3602 3660 3674
+ 1 3635
= 3640 3676
refl 3638
law 3678
subst 3677 82 83 461 3679
subst 3641 3642 3602 3675 3680
mulS 69 1
law 3682
subst 3637 3638 3602 3681 3683
intro 3684
gen 3685
mp 3605 3634 3686
gen 3687
gen 3688
mp 87 3599 3689
intro 3690
+ 112 17
* 3692 5
= 3693 1
* 1 18
* 5 3692
= 3696 1
+ 3095 64
+ 2949 2996
= 3699 1
+ 70 64
+ 148 2996
+ 148 1
= 3702 3703
spec 66 1 461
spec 65 5 3705
refl 3701
law 3707
subst 3704 64 59 3706 3708
+ 1 2996
= 3699 3710
spec 65 17 3705
refl 3698
law 3713
subst 3711 3095 70 3712 3714
subst 3700 3701 77 3709 3715
* 5 113
+ 2949 59
= 3717 3718
spec 74 1 461
spec 73 17 3720
spec 3719 5 3721
subst 3697 3698 77 3716 3722
* 3692 1
* 1 3692
= 3724 3725
spec 66 18 461
spec 3726 1 3727
subst 3694 3695 77 3723 3728
gen 3729
gen 3730
gen 3731
mp 81 3691 3732
intro 3733
* 17 2724
* 17 176
+ 69 3736
= 3735 3737
imp 72 3738
all 3739
* 5 2491
+ 59 3614
= 3741 3742
ind 72
* 17 2493
= 3745 1
= 69 1
+ 59 0
+ 69 0
= 3749 3662
refl 3748
law 3751
subst 3750 0 3614 3629 3752
= 1 3749
add0 59
law 3755
subst 3754 3748 59 3756 3752
subst 3747 3748 3742 3753 3757
= 3745 70
refl 3741
law 3760
subst 3759 2491 1 2497 3761
subst 3746 59 3742 3758 3762
mp 3743 3744 3763
* 112 2738
= 3765 1
* 17 9
s 18
* 112 3768
= 3769 1
+ 68 17
* 112 18
+ 3772 112
= 3773 1
+ 71 17
+ 3635 148
+ 3776 112
= 3777 1
+ 70 17
+ 69 3779
+ 148 112
+ 3635 3781
+ 3635 1
= 3782 3783
* 112 6
= 1 3785
mulS 17 1
law 3787
refl 3736
law 3789
subst 3786 3736 3779 3788 3790
refl 3780
law 3792
subst 3784 3779 3736 3791 3793
+ 3776 1
+ 3635 3703
= 3795 3796
* 127 112
+ 3798 5
+ 3799 1
+ 3798 8
= 3800 3801
all 3802
spec 23 69 461
spec 3803 70 3804
spec 3797 17 3805
subst 3778 3780 3737 3794 3806
= 3773 1810
refl 3771
law 3809
subst 3808 68 71 461 3810
subst 3774 3775 3737 3807 3811
mulS 17 8
law 3813
subst 3770 3771 3737 3812 3814
= 3765 3103
addS 5 1
law 3817
refl 3735
law 3819
subst 3816 2724 9 3818 3820
subst 3766 3767 3737 3815 3821
intro 3822
gen 3823
mp 3740 3764 3824
gen 3825
gen 3826
mp 75 3734 3827
intro 3828
* 176 5
= 3601 3830
imp 65 3831
all 3832
= 3607 48
ind 65
= 3614 1
* 0 5
= 1 3837
spec 49 1 461
refl 48
law 3840
subst 3838 48 0 3839 3841
subst 3836 0 48 3842 3619
mp 3834 3835 3843
= 3651 1
= 3648 1
+ 64 5
* 6 17
= 1 3848
spec 62 1 461
spec 61 5 3850
refl 3830
law 3852
subst 3849 3830 3847 3851 3853
= 3648 42
refl 3646
law 3856
subst 3855 59 64 461 3857
subst 3846 3847 3830 3854 3858
subst 3845 3646 3830 3859 3654
intro 3860
gen 3861
mp 3833 3844 3862
gen 3863
mp 67 3829 3864
intro 3865
* 6 176
+ 3601 176
= 3867 3868
imp 61 3869
all 3870
* 176 0
+ 3607 0
= 3872 3873
ind 61
* 6 0
= 3876 1
+ 3614 0
= 1 3878
add0 3607
law 3880
refl 3873
law 3882
subst 3879 3873 3607 3881 3883
subst 3613 3607 3873 3884 3622
mul0 176
law 3886
subst 3877 0 3873 3885 3887
mp 3874 3875 3888
* 159 6
= 3890 1
+ 58 6
* 159 5
+ 3893 159
= 3894 1
+ 60 6
+ 69 5
+ 3897 159
= 3898 1
+ 60 5
s 3900
+ 3897 17
s 3902
= 3903 1
+ 3646 1
s 3905
+ 3648 5
s 3907
= 3908 1
+ 3646 176
+ 3648 6
= 3911 2726
refl 3910
law 3913
subst 3912 3646 3601 3657 3914
= 1 3911
addS 3646 1
law 3917
subst 3916 3910 3906 3918 3914
subst 3909 3910 3868 3915 3919
= 3903 176
+ 3897 1
+ 3662 5
= 3922 3923
+ 3635 5
+ 3925 1
+ 3783 5
= 3926 3927
all 3928
spec 29 59 461
spec 3929 1 3930
spec 3924 5 3931
refl 3901
law 3933
subst 3921 3900 3905 3932 3934
subst 3904 3906 3868 3920 3935
addS 60 5
law 3937
subst 3899 3901 3868 3936 3938
= 3894 2730
refl 3892
law 3941
subst 3940 58 60 461 3942
subst 3895 3896 3868 3939 3943
mulS 6 1
law 3945
subst 3891 3892 3868 3944 3946
intro 3947
gen 3948
mp 3871 3889 3949
gen 3950
mp 63 3866 3951
intro 3952
* 51 176
= 3954 176
imp 56 3955
all 3956
* 51 0
= 3958 0
ind 56
mul0 51
law 3961
mp 3959 3960 3962
* 51 6
= 3964 1
+ 55 51
+ 331 51
= 3967 1
+ 55 0
s 3969
+ 331 0
s 3971
= 3972 1
s 55
= 332 176
refl 3974
law 3976
subst 3975 55 1 461 3977
= 3972 176
add0 55
law 3980
refl 3970
law 3982
subst 3979 3969 55 3981 3983
subst 3973 3974 176 3978 3984
addS 55 0
law 3986
subst 3968 3970 176 3985 3987
mulS 51 1
law 3989
subst 3965 3966 176 3988 3990
intro 3991
gen 3992
mp 3957 3963 3993
mp 57 3953 3994
intro 3995
* 5 51
= 3997 1
+ 3607 1
+ 3614 5
= 4000 1
= 4000 13
refl 3999
law 4003
subst 4002 3607 0 3619 4004
subst 4001 2 1 3587 4005
mulS 1 0
law 4007
subst 3998 3999 1 4006 4008
gen 4009
mp 54 3996 4010
intro 4011
* 0 176
= 4013 0
imp 49 4014
all 4015
* 0 0
= 4017 0
ind 49
mul0 0
law 4020
mp 4018 4019 4021
* 0 6
= 4023 1
+ 48 0
+ 3837 0
= 4026 1
add0 48
law 4028
subst 4027 48 0 461 4029
mulS 0 1
law 4031
subst 4024 4025 0 4030 4032
intro 4033
gen 4034
mp 4016 4022 4035
mp 50 4012 4036
intro 4037
= 113 25
imp 4039 1806
= 128 8
= 127 5
imp 4041 4042
all 4043
spec 40 17 461
spec 4044 5 4045
spec 4040 1 4046
= 135 1
= 2842 1
spec 14 5 2486
subst 4049 13 8 4050 461
subst 4048 42 8 4051 2885
mp 36 4047 4052
intro 4053
gen 4054
gen 4055
gen 4056
mp 47 4038 4057
intro 4058
+ 17 176
= 4060 2724
imp 4061 37
imp 38 4062
all 4063
= 2493 2491
imp 4065 104
ind 38
subst 3567 2491 1 2497 461
subst 1632 2493 1 4068 2747
intro 4069
mp 4066 4067 4070
= 2837 9
inj 25 8
law 4073
+ 112 6
= 4075 1
subst 4076 2724 9 3818 461
= 1 4075
addS 17 1
law 4079
refl 4060
law 4081
subst 4078 4060 2837 4080 4082
subst 2840 4060 9 4077 4083
mp 4072 4074 4084
mp 36 461 4085
intro 4086
intro 4087
gen 4088
mp 4064 4071 4089
gen 4090
gen 4091
mp 41 4059 4092
intro 4093
+ 112 18
= 4095 1
+ 3692 5
= 4097 1
+ 401 1
+ 17 112
+ 4100 1
+ 17 113
= 4101 4102
spec 3354 17 3355
spec 4103 1 4104
= 4097 13
spec 2853 5 2854
refl 19
law 4108
subst 4106 18 401 4107 4109
subst 4098 4099 31 4105 4110
= 1 4097
+ 3692 1
+ 112 25
= 4113 4114
= 3491 3396
all 4116
spec 23 17 461
spec 4117 5 4118
spec 4115 1 4119
subst 4112 19 20 4120 4109
subst 4096 19 31 4111 4121
gen 4122
gen 4123
gen 4124
mp 35 4094 4125
intro 4126
+ 17 13
+ 135 17
= 1 4129
spec 4117 1 4118
spec 3353 5 4131
refl 26
law 4133
subst 4130 26 4128 4132 4134
= 4095 113
refl 20
law 4137
subst 4136 8 13 2758 4138
subst 4096 4128 26 4135 4139
subst 4098 20 26 4140 4120
gen 4141
gen 4142
gen 4143
mp 30 4127 4144
intro 4145
+ 18 176
+ 17 2724
= 4147 4148
imp 21 4149
all 4150
+ 8 0
+ 5 2491
= 4152 4153
ind 21
+ 18 0
= 4156 1
= 18 25
= 1 2493
refl 2491
law 4160
subst 4159 2491 1 2497 4161
refl 8
law 4163
subst 4158 1 2491 4162 4164
add0 8
law 4166
subst 4157 8 4153 4165 4167
mp 4154 4155 4168
+ 3692 6
= 4170 1
s 19
s 4097
= 4173 1
s 20
s 4095
= 4176 1
+ 17 9
+ 112 3768
= 4179 113
= 1 2738
subst 4181 2724 9 3818 2806
refl 4178
law 4183
subst 4180 9 2724 4182 4184
= 1 4179
addS 17 8
law 4187
subst 4186 4178 4175 4188 4184
subst 4177 4178 4148 4185 4189
= 4173 176
refl 4172
law 4192
subst 4191 19 20 461 4193
subst 4174 4175 4148 4190 4194
addS 18 1
law 4196
subst 4171 4172 4148 4195 4197
intro 4198
gen 4199
mp 4151 4169 4200
gen 4201
gen 4202
mp 24 4146 4203
intro 4204
+ 176 5
= 2724 4206
imp 14 4207
all 4208
= 2491 2
ind 14
+ 0 5
= 1 4212
refl 2
law 4214
subst 4213 2 1 3587 4215
subst 3565 1 2 4216 2497
mp 4210 4211 4217
= 3768 1
s 13
+ 6 17
= 1 4221
spec 11 1 461
spec 10 5 4223
refl 4206
law 4225
subst 4222 4206 4220 4224 4226
= 3768 176
refl 9
law 4229
subst 4228 8 13 461 4230
subst 4219 4220 4206 4227 4231
subst 2739 9 4206 4232 3818
intro 4233
gen 4234
mp 4209 4218 4235
gen 4236
mp 16 4205 4237
intro 4238
+ 6 176
s 2724
= 4240 4241
imp 10 4242
all 4243
+ 176 0
= 4245 2492
ind 10
+ 6 0
= 4248 1
subst 2688 1 2491 4162 2713
add0 176
law 4251
subst 4249 176 2492 4250 4252
mp 4246 4247 4253
+ 159 6
= 4255 1
s 7
s 2740
= 4258 1
s 9
s 3768
= 4261 176
refl 4260
law 4263
subst 4262 9 2724 4182 4264
= 4258 176
refl 4257
law 4267
subst 4266 7 9 461 4268
subst 4259 4260 4241 4265 4269
addS 6 1
law 4271
subst 4256 4257 4241 4270 4272
intro 4273
gen 4274
mp 4244 4254 4275
gen 4276
mp 12 4239 4277
intro 4278
+ 0 176
= 4280 176
imp 3 4281
all 4282
+ 0 0
= 4284 0
ind 3
add0 0
law 4287
mp 4285 4286 4288
+ 0 6
= 4290 1
s 2
s 4212
= 4293 176
refl 4292
law 4295
subst 4294 2 1 461 4296
addS 0 1
law 4298
subst 4291 4292 176 4297 4299
intro 4300
gen 4301
mp 4283 4289 4302
mp 4 4279 4303"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n2) * n1))) + n11)) → False)) → False) → False)) → False) → (((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n2) * n1))) + n13)) → False)) → False) → False)) → False) → (((((n12 + n11) = n13) → False) → ((n13 + n11) = n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n2) * n1))) + n8)) → False)) → False) → False)) → False) → (((((n7 + n6) = n8) → False) → ((n8 + n6) = n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n2) * n1))) + n11)))) ∧ ((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n2) * n1))) + n13)))) ∧ ((((n12 + n11) = n13) → False) → ((n13 + n11) = n12)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n2) * n1))) + n8)))) ∧ ((((n7 + n6) = n8) → False) → ((n8 + n6) = n7)))))) ∧ (n4 = (n5 * n6)))))))))))) :=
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
