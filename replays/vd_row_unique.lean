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
v n12
* 27 69
s 70
= 51 71
imp 72 9
all 73
imp 74 9
v n13
* 3 71
+ 77 13
= 76 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 75 83
imp 84 9
v n11
s 86
* 87 69
s 88
= 44 89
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
s 53
* 124 23
s 125
= 123 126
imp 127 9
all 128
imp 129 9
* 3 126
+ 131 121
= 26 132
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
imp 49 151
all 152
imp 153 9
imp 42 154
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
+ 53 3
= 166 29
imp 167 9
all 168
imp 169 9
+ 34 52
= 13 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 170 176
imp 177 9
imp 178 154
imp 179 9
imp 180 9
imp 22 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 186 9
all 187
imp 188 9
= 5 3
imp 189 190
imp 165 191
all 192
all 193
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
= 346 332
imp 347 89
all 348
imp 349 89
+ 337 112
= 17 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 350 356
imp 357 89
= 7 0
imp 359 89
all 360
imp 361 89
v n10
* 214 363
s 364
= 160 365
imp 366 89
all 367
imp 368 89
v n11
* 1 365
+ 371 17
= 370 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 369 377
imp 378 89
v n9
s 380
* 381 363
s 382
= 7 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 5
= 370 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
+ 5 17
= 397 1
imp 398 89
= 42 5
imp 399 400
imp 401 89
imp 396 402
imp 403 89
imp 404 89
imp 379 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
s 69
+ 414 1
s 234
* 416 127
s 417
= 415 418
imp 419 89
all 420
imp 421 89
* 1 418
+ 423 69
= 213 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 422 429
imp 430 89
imp 431 89
imp 413 432
imp 433 89
imp 434 89
imp 309 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 362 443
all 444
imp 445 89
imp 358 446
imp 447 89
imp 448 89
imp 345 449
imp 450 89
imp 451 89
all 452
imp 453 89
imp 454 89
all 455
imp 456 89
= 1 51
imp 457 458
all 459
all 460
all 461
all 462
s 211
* 464 5
s 465
= 346 466
imp 467 89
all 468
imp 469 89
* 1 466
+ 471 112
= 17 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 470 477
imp 478 89
= 7 214
imp 480 89
all 481
imp 482 89
* 214 370
s 484
= 160 485
imp 486 89
all 487
imp 488 89
v n12
* 1 485
+ 491 17
= 490 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 489 497
imp 498 89
s 363
* 500 370
s 501
= 7 502
imp 503 89
all 504
imp 505 89
* 1 502
+ 507 5
= 490 508
imp 509 89
all 510
imp 511 89
imp 512 89
imp 506 513
imp 514 89
imp 515 402
imp 516 89
imp 517 89
imp 499 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
imp 526 432
imp 527 89
imp 528 89
imp 309 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 534 89
all 535
imp 536 89
imp 483 537
all 538
imp 539 89
imp 479 540
imp 541 89
imp 542 89
imp 345 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
v n6
s 552
* 553 5
s 554
= 212 555
imp 556 89
all 557
imp 558 89
* 1 555
+ 560 127
= 17 561
imp 562 89
all 563
imp 564 89
imp 565 89
imp 559 566
imp 567 89
v n7
= 7 569
imp 570 89
all 571
imp 572 89
v n13
* 214 574
s 575
= 160 576
imp 577 89
all 578
imp 579 89
v n14
* 1 576
+ 582 17
= 581 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 580 588
imp 589 89
s 490
* 591 574
s 592
= 7 593
imp 594 89
all 595
imp 596 89
* 1 593
+ 598 5
= 581 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 597 604
imp 605 89
imp 606 402
imp 607 89
imp 608 89
imp 590 609
imp 610 89
imp 611 89
all 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 432
imp 618 89
imp 619 89
imp 309 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 573 628
all 629
imp 630 89
imp 568 631
imp 632 89
imp 633 89
imp 345 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
v n8
* 553 643
s 644
= 160 645
imp 646 89
all 647
imp 648 89
* 1 645
+ 650 17
= 380 651
imp 652 89
all 653
imp 654 89
imp 655 89
imp 649 656
imp 657 89
s 569
* 659 643
s 660
= 7 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 5
= 380 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
imp 674 402
imp 675 89
imp 676 89
imp 658 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
= 17 59
imp 686 89
imp 685 687
imp 688 89
imp 689 89
imp 642 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
imp 551 698
all 699
all 700
all 701
all 702
all 703
= 135 17
imp 705 89
= 18 112
imp 706 707
= 25 112
imp 115 709
imp 710 104
imp 708 711
all 712
all 713
all 714
all 715
* 214 569
s 717
= 160 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 17
= 643 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 553 569
s 732
= 7 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 5
= 643 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
+ 5 112
= 747 1
imp 748 89
+ 1 112
= 750 5
imp 749 751
imp 752 89
imp 746 753
imp 754 89
imp 755 89
imp 731 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 746 402
imp 765 89
imp 766 89
imp 731 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
imp 775 104
imp 764 776
all 777
all 778
all 779
all 780
all 781
all 782
* 214 5
s 784
= 212 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 127
= 17 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
= 7 552
imp 799 89
all 800
imp 801 89
* 214 490
s 803
= 160 804
imp 805 89
all 806
imp 807 89
* 1 804
+ 809 17
= 574 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
s 370
* 818 490
s 819
= 7 820
imp 821 89
all 822
imp 823 89
* 1 820
+ 825 5
= 574 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 824 831
imp 832 89
imp 833 402
imp 834 89
imp 835 89
imp 817 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 432
imp 845 89
imp 846 89
imp 309 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 802 855
all 856
imp 857 89
imp 798 858
imp 859 89
imp 860 89
imp 345 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
= 346 785
imp 870 89
all 871
imp 872 89
+ 790 112
= 17 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 873 879
imp 880 89
imp 881 858
imp 882 89
imp 883 89
imp 345 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 104
imp 869 893
all 894
all 895
s 214
* 897 5
s 898
= 212 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 127
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
= 7 553
imp 913 89
all 914
imp 915 89
imp 916 855
all 917
imp 918 89
imp 912 919
imp 920 89
imp 921 89
imp 345 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 346 899
imp 931 89
all 932
imp 933 89
+ 904 112
= 17 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 934 940
imp 941 89
imp 942 919
imp 943 89
imp 944 89
imp 345 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 104
imp 930 954
all 955
all 956
imp 896 957
all 958
= 212 332
imp 960 89
all 961
imp 962 89
+ 337 127
= 17 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 963 969
imp 970 89
imp 362 537
all 972
imp 973 89
imp 971 974
imp 975 89
imp 976 89
imp 345 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 358 974
imp 986 89
imp 987 89
imp 345 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 104
imp 985 997
all 998
all 999
ind 896
= 17 1
= 1 5
imp 362 855
all 1004
imp 1005 89
imp 358 1006
imp 1007 89
imp 1008 89
imp 345 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 458
* 381 574
s 1019
= 7 1020
imp 1021 89
all 1022
imp 1023 89
* 1 1020
+ 1025 5
= 581 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1024 1031
imp 1032 89
imp 1033 402
imp 1034 89
imp 1035 89
imp 590 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 432
imp 1045 89
imp 1046 89
imp 309 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 362 1055
all 1056
imp 1057 89
imp 358 1058
imp 1059 89
imp 1060 89
imp 345 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 458
all 1070
v n15
= 1072 372
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 369 1077
imp 1078 89
= 1072 389
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 387 1084
imp 1085 89
imp 1086 402
imp 1087 89
imp 1088 89
imp 1079 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 432
imp 1098 89
imp 1099 89
imp 309 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 362 1108
all 1109
imp 1110 89
imp 358 1111
imp 1112 89
imp 1113 89
imp 345 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 458
all 1123
all 1124
hyp
spec 462 127 1126
spec 1125 112 1127
spec 1071 17 1128
spec 1018 1 1129
mp 996 1130 1126
refl 1
law 1132
subst 1003 1 51 1131 1133
spec 1018 5 1129
mp 985 1135 1126
subst 1002 51 1 1134 1136
intro 1137
intro 1138
gen 1139
gen 1140
mp 1000 1001 1141
* 659 5
s 1143
= 212 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 127
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
= 7 643
imp 1158 89
all 1159
imp 1160 89
* 214 581
s 1162
= 160 1163
imp 1164 89
all 1165
imp 1166 89
* 1 1163
+ 1168 17
= 1072 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1167 1174
imp 1175 89
s 574
* 1177 581
s 1178
= 7 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 5
= 1072 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
imp 1192 402
imp 1193 89
imp 1194 89
imp 1176 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 432
imp 1204 89
imp 1205 89
imp 309 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1161 1214
all 1215
imp 1216 89
imp 1157 1217
imp 1218 89
imp 1219 89
imp 345 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
* 659 380
s 1229
= 160 1230
imp 1231 89
all 1232
imp 1233 89
* 1 1230
+ 1235 17
= 363 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1234 1241
imp 1242 89
s 643
* 1244 380
s 1245
= 7 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 5
= 363 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
imp 1259 402
imp 1260 89
imp 1261 89
imp 1243 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
= 112 59
imp 1271 89
imp 1270 1272
imp 1273 89
imp 1274 89
imp 1228 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
s 553
* 1283 5
s 1284
= 346 1285
imp 1286 89
all 1287
imp 1288 89
* 1 1285
+ 1290 112
= 17 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1289 1296
imp 1297 89
= 7 659
imp 1299 89
all 1300
imp 1301 89
imp 1302 628
all 1303
imp 1304 89
imp 1298 1305
imp 1306 89
imp 1307 89
imp 345 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
* 1244 5
s 1317
= 212 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 127
= 17 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
= 7 380
imp 1332 89
all 1333
imp 1334 89
* 214 1072
s 1336
= 160 1337
imp 1338 89
all 1339
imp 1340 89
v n16
* 1 1337
+ 1343 17
= 1342 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1341 1349
imp 1350 89
s 581
* 1352 1072
s 1353
= 7 1354
imp 1355 89
all 1356
imp 1357 89
* 1 1354
+ 1359 5
= 1342 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1358 1365
imp 1366 89
imp 1367 402
imp 1368 89
imp 1369 89
imp 1351 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 432
imp 1379 89
imp 1380 89
imp 309 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1335 1389
all 1390
imp 1391 89
imp 1331 1392
imp 1393 89
imp 1394 89
imp 345 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
* 1244 363
s 1404
= 160 1405
imp 1406 89
all 1407
imp 1408 89
* 1 1405
+ 1410 17
= 370 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1409 1416
imp 1417 89
imp 1418 405
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 687
imp 1427 89
imp 1428 89
imp 1403 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1316 1437
imp 483 1214
all 1439
imp 1440 89
imp 479 1441
imp 1442 89
imp 1443 89
imp 345 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
* 214 1342
s 1453
= 160 1454
imp 1455 89
all 1456
imp 1457 89
v n17
* 1 1454
+ 1460 17
= 1459 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1458 1466
imp 1467 89
s 1072
* 1469 1342
s 1470
= 7 1471
imp 1472 89
all 1473
imp 1474 89
* 1 1471
+ 1476 5
= 1459 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
imp 1484 402
imp 1485 89
imp 1486 89
imp 1468 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 432
imp 1496 89
imp 1497 89
imp 309 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 573 1506
all 1507
imp 1508 89
imp 568 1509
imp 1510 89
imp 1511 89
imp 345 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
* 553 370
s 1521
= 160 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 17
= 490 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
imp 1535 518
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 687
imp 1544 89
imp 1545 89
imp 1520 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1452 1554
all 1555
* 500 1072
s 1557
= 7 1558
imp 1559 89
all 1560
imp 1561 89
* 1 1558
+ 1563 5
= 1342 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1562 1569
imp 1570 89
imp 1571 402
imp 1572 89
imp 1573 89
imp 1351 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 432
imp 1583 89
imp 1584 89
imp 309 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 483 1593
all 1594
imp 1595 89
imp 479 1596
imp 1597 89
imp 1598 89
imp 345 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
* 214 1459
s 1608
= 160 1609
imp 1610 89
all 1611
imp 1612 89
v n18
* 1 1609
+ 1615 17
= 1614 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1613 1621
imp 1622 89
* 591 1459
s 1624
= 7 1625
imp 1626 89
all 1627
imp 1628 89
* 1 1625
+ 1630 5
= 1614 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1629 1636
imp 1637 89
imp 1638 402
imp 1639 89
imp 1640 89
imp 1623 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 432
imp 1650 89
imp 1651 89
imp 309 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 573 1660
all 1661
imp 1662 89
imp 568 1663
imp 1664 89
imp 1665 89
imp 345 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
* 553 490
s 1675
= 160 1676
imp 1677 89
all 1678
imp 1679 89
* 1 1676
+ 1681 17
= 574 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1680 1687
imp 1688 89
* 659 490
s 1690
= 7 1691
imp 1692 89
all 1693
imp 1694 89
* 1 1691
+ 1696 5
= 574 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1695 1702
imp 1703 89
imp 1704 402
imp 1705 89
imp 1706 89
imp 1689 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 687
imp 1716 89
imp 1717 89
imp 1674 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1607 1726
all 1727
all 1728
= 1459 492
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 489 1734
imp 1735 89
= 1459 508
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 506 1741
imp 1742 89
imp 1743 402
imp 1744 89
imp 1745 89
imp 1736 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 432
imp 1755 89
imp 1756 89
imp 309 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 483 1765
all 1766
imp 1767 89
imp 479 1768
imp 1769 89
imp 1770 89
imp 345 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
v n19
= 1780 583
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 580 1785
imp 1786 89
= 1780 599
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 597 1792
imp 1793 89
imp 1794 402
imp 1795 89
imp 1796 89
imp 1787 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 432
imp 1806 89
imp 1807 89
imp 309 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 573 1816
all 1817
imp 1818 89
imp 568 1819
imp 1820 89
imp 1821 89
imp 345 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
= 581 651
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 649 1835
imp 1836 89
= 581 667
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 665 1842
imp 1843 89
imp 1844 402
imp 1845 89
imp 1846 89
imp 1837 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 687
imp 1856 89
imp 1857 89
imp 1830 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1779 1866
all 1867
all 1868
all 1869
spec 703 213 1126
spec 1870 127 1871
spec 1729 112 1872
spec 1556 17 1873
spec 1438 5 1874
mp 930 1875 1126
= 112 17
* 381 5
s 1878
= 212 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 127
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
= 7 363
imp 1893 89
all 1894
imp 1895 89
imp 1896 1506
all 1897
imp 1898 89
imp 1892 1899
imp 1900 89
imp 1901 89
imp 345 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
* 381 370
s 1911
= 160 1912
imp 1913 89
all 1914
imp 1915 89
* 1 1912
+ 1917 17
= 490 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1916 1923
imp 1924 89
imp 1925 518
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
= 127 59
imp 1934 89
imp 1933 1935
imp 1936 89
imp 1937 89
imp 1910 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
+ 214 1
s 659
* 1947 5
s 1948
= 1946 1949
imp 1950 89
all 1951
imp 1952 89
* 1 1949
+ 1954 213
= 17 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1953 1960
imp 1961 89
= 7 1244
imp 1963 89
all 1964
imp 1965 89
imp 1966 1214
all 1967
imp 1968 89
imp 1962 1969
imp 1970 89
imp 1971 89
imp 345 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
s 1244
* 1981 5
s 1982
= 346 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 112
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
= 7 381
imp 1997 89
all 1998
imp 1999 89
imp 2000 1389
all 2001
imp 2002 89
imp 1996 2003
imp 2004 89
imp 2005 89
imp 345 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
* 500 5
s 2015
= 212 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 127
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
= 7 370
imp 2030 89
all 2031
imp 2032 89
s 1342
* 2034 1459
s 2035
= 7 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 5
= 1614 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
imp 2049 402
imp 2050 89
imp 2051 89
imp 1623 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 432
imp 2061 89
imp 2062 89
imp 309 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2033 2071
all 2072
imp 2073 89
imp 2029 2074
imp 2075 89
imp 2076 89
imp 345 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
* 500 490
s 2086
= 160 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 17
= 574 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
imp 2100 836
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 687
imp 2109 89
imp 2110 89
imp 2085 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2014 2119
imp 483 1506
all 2121
imp 2122 89
imp 479 2123
imp 2124 89
imp 2125 89
imp 345 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
* 214 1614
s 2135
= 160 2136
imp 2137 89
all 2138
imp 2139 89
* 1 2136
+ 2141 17
= 1780 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2140 2147
imp 2148 89
s 1459
* 2150 1614
s 2151
= 7 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 5
= 1780 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
imp 2165 402
imp 2166 89
imp 2167 89
imp 2149 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 432
imp 2177 89
imp 2178 89
imp 309 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 573 2187
all 2188
imp 2189 89
imp 568 2190
imp 2191 89
imp 2192 89
imp 345 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
* 553 574
s 2202
= 160 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 17
= 581 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 609
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 687
imp 2225 89
imp 2226 89
imp 2201 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2134 2235
all 2236
* 500 1459
s 2238
= 7 2239
imp 2240 89
all 2241
imp 2242 89
* 1 2239
+ 2244 5
= 1614 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2243 2250
imp 2251 89
imp 2252 402
imp 2253 89
imp 2254 89
imp 1623 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 432
imp 2264 89
imp 2265 89
imp 309 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 483 2274
all 2275
imp 2276 89
imp 479 2277
imp 2278 89
imp 2279 89
imp 345 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
* 214 1780
s 2289
= 160 2290
imp 2291 89
all 2292
imp 2293 89
v n20
* 1 2290
+ 2296 17
= 2295 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2294 2302
imp 2303 89
* 591 1780
s 2305
= 7 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 5
= 2295 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
imp 2319 402
imp 2320 89
imp 2321 89
imp 2304 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 432
imp 2331 89
imp 2332 89
imp 309 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 573 2341
all 2342
imp 2343 89
imp 568 2344
imp 2345 89
imp 2346 89
imp 345 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
* 553 581
s 2356
= 160 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 17
= 1072 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
* 659 581
s 2371
= 7 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 5
= 1072 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
imp 2385 402
imp 2386 89
imp 2387 89
imp 2370 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 687
imp 2397 89
imp 2398 89
imp 2355 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2288 2407
all 2408
all 2409
= 1780 492
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 489 2415
imp 2416 89
= 1780 508
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 506 2422
imp 2423 89
imp 2424 402
imp 2425 89
imp 2426 89
imp 2417 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 432
imp 2436 89
imp 2437 89
imp 309 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 483 2446
all 2447
imp 2448 89
imp 479 2449
imp 2450 89
imp 2451 89
imp 345 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
v n21
= 2461 583
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 580 2466
imp 2467 89
= 2461 599
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 597 2473
imp 2474 89
imp 2475 402
imp 2476 89
imp 2477 89
imp 2468 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 432
imp 2487 89
imp 2488 89
imp 309 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 573 2497
all 2498
imp 2499 89
imp 568 2500
imp 2501 89
imp 2502 89
imp 345 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
= 1342 651
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 649 2516
imp 2517 89
= 1342 667
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 665 2523
imp 2524 89
imp 2525 402
imp 2526 89
imp 2527 89
imp 2518 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 687
imp 2537 89
imp 2538 89
imp 2511 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2460 2547
all 2548
all 2549
all 2550
spec 703 569 1126
spec 2551 552 2552
spec 2410 213 2553
spec 2237 127 2554
spec 2120 17 2555
mp 1980 2556 1126
= 127 112
= 213 127
= 552 1
* 112 17
* 127 112
= 2562 1
= 1 213
refl 127
law 2565
subst 2564 127 59 1126 2566
* 1 112
= 2568 69
= 1 127
+ 553 1
= 2571 1879
imp 2572 89
all 2573
imp 2574 89
+ 1884 552
= 17 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2575 2581
imp 2582 89
imp 2583 1899
imp 2584 89
imp 2585 89
imp 345 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
+ 659 1
= 2595 2016
imp 2596 89
all 2597
imp 2598 89
+ 2021 569
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 2074
imp 2608 89
imp 2609 89
imp 345 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
= 346 2016
imp 2619 89
all 2620
imp 2621 89
+ 2021 112
= 17 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2622 2628
imp 2629 89
imp 2630 2074
imp 2631 89
imp 2632 89
imp 345 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
= 127 1
imp 2641 2642
imp 2618 2643
* 818 5
s 2645
= 212 2646
imp 2647 89
all 2648
imp 2649 89
* 1 2646
+ 2651 127
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2650 2657
imp 2658 89
= 7 490
imp 2660 89
all 2661
imp 2662 89
imp 2663 2187
all 2664
imp 2665 89
imp 2659 2666
imp 2667 89
imp 2668 89
imp 345 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
= 346 2646
imp 2678 89
all 2679
imp 2680 89
+ 2651 112
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2681 2687
imp 2688 89
imp 2689 2666
imp 2690 89
imp 2691 89
imp 345 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 104
imp 2677 2701
all 2702
spec 2703 112 1126
spec 2644 5 2704
mp 2594 2705 1126
mp 1910 2706 1126
refl 112
law 2708
subst 2570 112 5 2707 2709
= 70 69
= 1 112
+ 5 127
= 2713 1
imp 2714 89
+ 1 127
= 2716 5
imp 2715 2717
imp 2718 89
imp 515 2719
imp 2720 89
imp 2721 89
imp 1925 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
+ 5 213
= 2731 1
imp 2732 89
+ 1 213
= 2734 5
imp 2733 2735
imp 2736 89
imp 833 2737
imp 2738 89
imp 2739 89
imp 2100 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
= 112 1
imp 2108 2749
imp 2748 2750
* 818 574
s 2752
= 160 2753
imp 2754 89
all 2755
imp 2756 89
* 1 2753
+ 2758 17
= 581 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2757 2764
imp 2765 89
imp 606 753
imp 2767 89
imp 2768 89
imp 2766 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2766 609
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 104
imp 2777 2786
all 2787
imp 1192 753
imp 2789 89
imp 2790 89
imp 1176 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 1203 104
imp 2799 2800
all 2801
all 2802
* 553 1072
s 2804
= 7 2805
imp 2806 89
all 2807
imp 2808 89
* 1 2805
+ 2810 5
= 1342 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2809 2816
imp 2817 89
imp 2818 753
imp 2819 89
imp 2820 89
imp 1351 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2818 402
imp 2830 89
imp 2831 89
imp 1351 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 104
imp 2829 2841
all 2842
all 2843
all 2844
= 1459 724
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 722 2850
imp 2851 89
= 1459 739
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 737 2857
imp 2858 89
imp 2859 753
imp 2860 89
imp 2861 89
imp 2852 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2859 402
imp 2871 89
imp 2872 89
imp 2852 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 104
imp 2870 2882
all 2883
all 2884
all 2885
all 2886
spec 782 380 1126
spec 2887 643 2888
spec 2845 569 2889
spec 2803 552 2890
spec 2788 17 2891
spec 2751 1 2892
mp 2730 2893 1126
mp 1933 2894 1126
refl 17
law 2896
subst 2712 17 1 2895 2897
refl 59
law 2899
subst 2711 1 17 2898 2900
subst 2569 5 112 2710 2901
subst 2563 59 127 2567 2902
subst 2560 2561 127 2903 1126
intro 2904
mp 1934 1126 1126
intro 2906
intro 2907
mp 1936 1126 2908
intro 2909
dne 2910
mp 1934 2905 2911
intro 2912
mp 1933 1126 1126
intro 2914
intro 2915
mp 1936 1126 2916
intro 2917
dne 2918
mp 1933 2913 2919
intro 2920
mp 1937 1126 1126
intro 2922
intro 2923
mp 1939 1126 2924
intro 2925
dne 2926
mp 1937 2921 2927
intro 2928
mp 1910 1126 1126
intro 2930
intro 2931
mp 1939 1126 2932
intro 2933
dne 2934
mp 1910 2929 2935
intro 2936
mp 1940 2937 1126
mp 2559 1126 2938
intro 2939
gen 2940
mp 1942 1126 2941
intro 2942
dne 2943
mp 2558 1126 2944
intro 2945
gen 2946
mp 1945 2557 2947
intro 2948
dne 2949
intro 2950
mp 1271 1126 1126
intro 2952
intro 2953
mp 1273 1126 2954
intro 2955
dne 2956
mp 1271 2951 2957
intro 2958
mp 1270 1126 1126
intro 2960
intro 2961
mp 1273 1126 2962
intro 2963
dne 2964
mp 1270 2959 2965
intro 2966
mp 1274 1126 1126
intro 2968
intro 2969
mp 1276 1126 2970
intro 2971
dne 2972
mp 1274 2967 2973
intro 2974
mp 1228 1126 1126
intro 2976
intro 2977
mp 1276 1126 2978
intro 2979
dne 2980
mp 1228 2975 2981
intro 2982
mp 1277 2983 1126
mp 1877 1126 2984
intro 2985
gen 2986
mp 1279 1126 2987
intro 2988
dne 2989
mp 37 1126 2990
intro 2991
gen 2992
mp 1282 1876 2993
intro 2994
dne 2995
intro 2996
intro 2997
gen 2998
gen 2999
intro 3000
gen 3001
mp 959 1142 3002
gen 3003
gen 3004
gen 3005
intro 3006
imp 1259 2719
imp 3008 89
imp 3009 89
imp 1243 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
+ 112 127
= 3018 17
imp 3019 89
+ 17 127
= 3021 112
imp 3020 3022
+ 112 213
= 3024 17
imp 3025 89
+ 17 213
= 3027 112
imp 3026 3028
+ 127 552
= 3030 112
imp 3031 89
+ 112 552
= 3033 127
imp 3032 3034
= 113 127
imp 130 3036
imp 3037 2560
imp 3035 3038
+ 213 5
= 3040 127
imp 3041 89
+ 127 5
= 3043 213
imp 3042 3044
+ 213 1
= 3046 127
imp 3047 89
= 128 213
imp 3048 3049
imp 3050 104
imp 3045 3051
all 3052
+ 552 5
= 3054 17
imp 3055 89
= 18 552
imp 3056 3057
+ 552 1
= 3059 17
imp 3060 89
= 25 552
imp 3061 3062
imp 3063 104
imp 3058 3064
all 3065
all 3066
spec 715 112 1126
spec 3067 17 3068
spec 3053 213 3069
spec 3039 127 3070
mp 3029 3071 1126
+ 127 213
= 3073 1
imp 3074 89
= 2734 127
imp 3075 3076
= 346 1246
imp 3078 89
all 3079
imp 3080 89
+ 1251 112
= 363 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
= 160 383
imp 3090 89
all 3091
imp 3092 89
+ 388 17
= 370 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
imp 396 104
imp 3101 3102
= 160 502
imp 3104 89
all 3105
imp 3106 89
+ 507 17
= 490 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 515 104
imp 3115 3116
all 3117
* 234 490
s 3119
= 160 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 17
= 574 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
= 7 3120
imp 3134 89
all 3135
imp 3136 89
+ 3125 5
= 574 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3137 3143
imp 3144 89
imp 3145 104
imp 3133 3146
all 3147
all 3148
= 581 302
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 300 3154
imp 3155 89
= 581 314
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 313 3161
imp 3162 89
imp 3163 104
imp 3156 3164
all 3165
all 3166
all 3167
spec 327 380 1126
spec 3168 643 3169
spec 3149 569 3170
spec 3118 1 3171
spec 3103 17 3172
mp 1259 3173 1126
mp 3089 3174 1126
imp 2735 89
imp 3176 2732
= 212 1230
imp 3178 89
all 3179
imp 3180 89
+ 1235 127
= 363 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
= 346 1405
imp 3190 89
all 3191
imp 3192 89
+ 1410 112
= 370 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
= 7 1405
imp 3202 89
all 3203
imp 3204 89
+ 1410 5
= 370 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 3213 1002
imp 3201 3214
= 7 1912
imp 3216 89
all 3217
imp 3218 89
+ 1917 5
= 490 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3219 3225
imp 3226 89
imp 3227 104
imp 1925 3228
all 3229
spec 3149 552 3170
spec 3230 5 3231
spec 3215 112 3232
mp 1243 3233 1126
mp 3189 3234 1126
subst 3177 5 112 3235 1126
subst 3077 1 17 3175 3236
mp 3023 3072 3237
intro 3238
mp 2718 1126 1126
intro 3240
intro 3241
mp 3008 1126 3242
intro 3243
dne 3244
mp 2718 3239 3245
intro 3246
mp 1259 1126 1126
intro 3248
intro 3249
mp 3008 1126 3250
intro 3251
dne 3252
mp 1259 3247 3253
intro 3254
mp 3009 1126 1126
intro 3256
intro 3257
mp 3011 1126 3258
intro 3259
dne 3260
mp 3009 3255 3261
intro 3262
mp 1243 1126 1126
intro 3264
intro 3265
mp 3011 1126 3266
intro 3267
dne 3268
mp 1243 3263 3269
intro 3270
mp 3012 3271 1126
mp 2559 1126 3272
intro 3273
gen 3274
mp 3014 1126 3275
intro 3276
dne 3277
mp 2558 1126 3278
intro 3279
gen 3280
mp 3017 1126 3281
intro 3282
dne 3283
intro 3284
mp 752 1126 1126
intro 3286
intro 3287
mp 754 1126 3288
intro 3289
dne 3290
mp 752 3285 3291
intro 3292
mp 746 1126 1126
intro 3294
intro 3295
mp 754 1126 3296
intro 3297
dne 3298
mp 746 3293 3299
intro 3300
mp 755 1126 1126
intro 3302
intro 3303
mp 757 1126 3304
intro 3305
dne 3306
mp 755 3301 3307
intro 3308
mp 731 1126 1126
intro 3310
intro 3311
mp 757 1126 3312
intro 3313
dne 3314
mp 731 3309 3315
intro 3316
mp 758 3317 1126
mp 1877 1126 3318
intro 3319
gen 3320
mp 760 1126 3321
intro 3322
dne 3323
mp 37 1126 3324
intro 3325
gen 3326
mp 763 1126 3327
intro 3328
dne 3329
intro 3330
intro 3331
gen 3332
gen 3333
gen 3334
gen 3335
gen 3336
gen 3337
mp 783 3007 3338
intro 3339
= 18 25
= 750 13
= 112 5
imp 3342 3343
all 3344
spec 46 5 1126
spec 3345 1 3346
spec 44 17 3347
+ 112 17
= 3349 1
= 1 135
refl 25
law 3352
subst 3351 25 112 1126 3353
subst 3350 112 25 3354 1126
mp 3341 3348 3355
intro 3356
mp 115 1126 1126
mp 709 3357 3358
mp 104 1126 3359
intro 3360
= 17 112
= 135 1
= 3043 1
subst 3364 17 112 1126 1126
= 135 13
subst 3366 17 112 1126 3353
subst 3363 113 112 3365 3367
mp 709 3357 3368
intro 3369
imp 3036 89
all 3371
imp 3372 89
= 128 5
imp 3374 89
all 3375
imp 3376 89
= 8 127
imp 3378 89
all 3379
imp 3380 89
imp 3381 2749
imp 3377 3382
spec 202 17 1126
spec 3383 112 3384
spec 3371 5 1126
mp 707 3386 1126
intro 3387
mp 3373 3385 3388
spec 130 1 1126
mp 114 3390 1126
intro 3391
mp 132 3389 3392
mp 3362 3370 3393
mp 104 1126 3394
intro 3395
mp 115 3361 3396
intro 3397
dne 3398
intro 3399
mp 706 1126 1126
mp 707 3400 3401
mp 104 1126 3402
intro 3403
= 135 113
spec 44 112 3347
= 133 1
= 1 3043
refl 113
law 3409
subst 3408 113 17 1126 3410
subst 3407 17 113 3411 1126
mp 3405 3406 3412
intro 3413
subst 3363 112 17 1126 1126
= 3043 13
subst 3416 112 17 1126 3410
subst 3364 25 17 3415 3417
mp 114 3414 3418
intro 3419
= 3046 5
imp 3421 89
all 3422
imp 3423 89
= 8 213
imp 3425 89
all 3426
imp 3427 89
imp 3428 2642
imp 3424 3429
spec 202 112 1126
spec 3430 17 3431
spec 130 5 1126
mp 705 3433 1126
intro 3434
mp 132 3432 3435
spec 3371 1 1126
mp 709 3437 1126
intro 3438
mp 3373 3436 3439
mp 1877 3420 3440
intro 3441
mp 709 3442 3358
mp 104 1126 3443
intro 3444
mp 104 1126 3413
intro 3446
mp 115 3445 3447
intro 3448
dne 3449
mp 104 1126 3450
intro 3451
mp 706 3404 3452
intro 3453
dne 3454
intro 3455
intro 3456
gen 3457
gen 3458
gen 3459
gen 3460
mp 716 3340 3461
intro 3462
imp 1282 89
imp 1426 1935
imp 3465 89
imp 3466 89
imp 1403 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
* 553 112
s 3476
= 160 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 17
= 127 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
* 1283 112
s 3491
= 415 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 69
= 127 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
imp 3505 89
imp 1426 3506
imp 3507 89
imp 3508 89
imp 3490 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
= 212 211
imp 3517 89
all 3518
imp 3519 89
spec 538 112 1126
spec 92 234 1126
mp 3520 3521 3522
= 213 59
imp 3524 89
imp 1933 3525
imp 3526 89
imp 3527 89
imp 1910 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
= 552 59
imp 3537 89
imp 2108 3538
imp 3539 89
imp 3540 89
imp 2085 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
= 1946 1879
imp 3550 89
all 3551
imp 3552 89
+ 1884 213
= 17 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
imp 3561 1899
imp 3562 89
imp 3563 89
imp 345 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
= 213 70
imp 3573 89
imp 1933 3574
imp 3575 89
imp 3576 89
imp 3572 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
spec 3547 5 1126
spec 3580 1 1126
= 213 338
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 336 3589
imp 3590 89
= 346 1144
imp 3592 89
all 3593
imp 3594 89
+ 1149 112
= 213 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3595 3601
imp 3602 89
= 643 302
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 300 3608
imp 3609 89
= 643 424
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 422 3615
imp 3616 89
imp 3617 89
imp 1203 3618
imp 3619 89
imp 3620 89
imp 3610 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 1161 3629
all 3630
imp 3631 89
imp 3603 3632
imp 3633 89
imp 3634 89
imp 3591 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
spec 1401 112 1126
* 51 112
s 3642
= 330 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 51
= 127 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
* 234 552
s 3657
= 160 3658
imp 3659 89
all 3660
imp 3661 89
* 1 3658
+ 3663 17
= 569 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3662 3669
imp 3670 89
* 416 552
s 3672
= 415 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 69
= 569 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
imp 3686 89
imp 617 3687
imp 3688 89
imp 3689 89
imp 3671 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 573 3698
all 3699
imp 3700 89
imp 3490 3701
imp 3702 89
imp 3703 89
imp 3656 3704
imp 3705 89
spec 3638 17 1126
mp 3656 1126 1126
mp 3490 1126 1126
* 234 569
s 3710
= 160 3711
imp 3712 89
all 3713
imp 3714 89
* 1 3711
+ 3716 17
= 643 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3715 3722
imp 3723 89
* 416 569
s 3725
= 415 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 69
= 643 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 89
imp 1203 3740
imp 3741 89
imp 3742 89
imp 3724 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 1966 3751
spec 3752 1 1126
+ 569 1
= 3754 659
imp 3755 89
all 3756
imp 3757 89
= 160 643
imp 3759 89
all 3760
imp 3761 89
+ 643 1
= 3763 5
imp 3764 89
all 3765
imp 3766 89
imp 3767 195
imp 3762 3768
= 346 17
imp 3770 89
all 3771
imp 3772 89
= 346 5
imp 3774 89
all 3775
imp 3776 89
imp 108 3777
imp 3773 3778
all 3779
spec 125 176 1126
spec 3780 552 3781
spec 3769 553 3782
mp 573 3783 1126
spec 102 552 1126
mp 3758 3784 3785
mp 1302 3753 3786
intro 3787
gen 3788
mp 3700 3709 3789
intro 3790
mp 3703 3708 3791
intro 3792
mp 3706 3707 3793
intro 3794
mp 3640 3641 3795
intro 3796
mp 1403 1126 3797
mp 1426 1126 1126
= 1946 3492
imp 3800 89
all 3801
imp 3802 89
+ 3497 213
= 127 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3803 3809
imp 3810 89
* 1947 127
s 3812
= 2571 3813
imp 3814 89
all 3815
imp 3816 89
* 1 3813
+ 3818 552
= 213 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3817 3824
imp 3825 89
= 7 3813
imp 3827 89
all 3828
imp 3829 89
+ 3818 5
= 213 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
= 213 1
imp 3838 3839
imp 3826 3840
* 1981 213
s 3842
= 160 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 17
= 552 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
= 7 3843
imp 3857 89
all 3858
imp 3859 89
+ 3848 5
= 552 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
imp 3868 104
imp 3856 3869
all 3870
= 7 3658
imp 3872 89
all 3873
imp 3874 89
+ 3663 5
= 569 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 3883 104
imp 3671 3884
all 3885
all 3886
= 643 314
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 313 3892
imp 3893 89
imp 3894 104
imp 3610 3895
all 3896
all 3897
all 3898
spec 327 112 1126
spec 3899 17 3900
spec 3887 214 3901
spec 3871 127 3902
spec 3841 59 3903
mp 3811 3904 1126
mp 3505 3905 1126
mp 1934 3799 3906
intro 3907
mp 3466 3798 3908
intro 3909
mp 3469 3584 3910
intro 3911
mp 3582 3583 3912
intro 3913
intro 3914
mp 3505 1126 1126
intro 3916
intro 3917
mp 3507 1126 3918
intro 3919
dne 3920
mp 3505 3915 3921
intro 3922
intro 3799
intro 3924
mp 3507 1126 3925
intro 3926
dne 3927
mp 1426 3923 3928
intro 3929
mp 3508 1126 1126
intro 3931
intro 3932
mp 3510 1126 3933
intro 3934
dne 3935
mp 3508 3930 3936
intro 3937
intro 3709
intro 3939
mp 3510 1126 3940
intro 3941
dne 3942
mp 3490 3938 3943
intro 3944
mp 3511 3945 1126
mp 3549 1126 3946
intro 3947
gen 3948
mp 3513 1126 3949
intro 3950
dne 3951
mp 3536 1126 3952
intro 3953
gen 3954
mp 3516 3523 3955
intro 3956
dne 3957
intro 3958
mp 539 1126 1126
intro 3960
intro 3961
mp 541 1126 3962
intro 3963
dne 3964
mp 539 3959 3965
intro 3966
mp 479 1126 1126
intro 3968
intro 3969
mp 541 1126 3970
intro 3971
dne 3972
mp 479 3967 3973
intro 3974
mp 542 1126 1126
intro 3976
intro 3977
mp 544 1126 3978
intro 3979
dne 3980
mp 542 3975 3981
intro 3982
mp 345 1126 1126
intro 3984
intro 3985
mp 544 1126 3986
intro 3987
dne 3988
mp 345 3983 3989
intro 3990
mp 545 3991 1126
mp 3475 1126 3992
intro 3993
gen 3994
mp 547 1126 3995
intro 3996
dne 3997
mp 3464 1126 3998
intro 3999
gen 4000
mp 550 1126 4001
intro 4002
dne 4003
intro 4004
gen 4005
gen 4006
gen 4007
gen 4008
gen 4009
mp 704 3463 4010
intro 4011
= 5 51
= 17 51
* 51 17
s 4015
= 212 4016
imp 4017 89
all 4018
imp 4019 89
* 1 4016
+ 4021 127
= 112 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4020 4027
imp 4028 89
= 7 4016
imp 4030 89
all 4031
imp 4032 89
+ 4021 5
= 112 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4033 4039
imp 4040 89
imp 4041 2749
imp 4029 4042
= 160 3643
imp 4044 89
all 4045
imp 4046 89
+ 3648 17
= 127 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4047 4053
imp 4054 89
= 7 3643
imp 4056 89
all 4057
imp 4058 89
+ 3648 5
= 127 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 4059 4065
imp 4066 89
imp 4067 104
imp 4055 4068
all 4069
= 552 302
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 300 4075
imp 4076 89
= 552 314
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 313 4082
imp 4083 89
imp 4084 104
imp 4077 4085
all 4086
all 4087
all 4088
spec 327 5 1126
spec 4089 1 4090
spec 325 0 4091
spec 4070 17 4092
spec 4043 51 4093
mp 358 4094 1126
mp 345 4095 1126
intro 4096
mp 445 1126 1126
intro 4098
intro 4099
mp 447 1126 4100
intro 4101
dne 4102
mp 445 4097 4103
intro 4104
mp 358 1126 1126
intro 4106
intro 4107
mp 447 1126 4108
intro 4109
dne 4110
mp 358 4105 4111
intro 4112
mp 448 1126 1126
intro 4114
intro 4115
mp 450 1126 4116
intro 4117
dne 4118
mp 448 4113 4119
intro 4120
mp 450 1126 3986
intro 4122
dne 4123
mp 345 4121 4124
intro 4125
mp 451 4126 1126
mp 4014 1126 4127
intro 4128
gen 4129
mp 453 1126 4130
intro 4131
dne 4132
mp 4013 1126 4133
intro 4134
gen 4135
mp 456 1126 4136
intro 4137
dne 4138
intro 4139
gen 4140
gen 4141
gen 4142
gen 4143
mp 463 4012 4144
intro 4145
* 296 1
+ 4147 5
= 4148 213
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 313 4153
imp 4154 89
+ 4147 17
= 4156 213
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 300 4161
imp 4162 89
* 211 213
s 4164
= 346 4165
imp 4166 89
all 4167
imp 4168 89
* 4165 1
+ 4170 112
= 4171 552
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4169 4176
imp 4177 89
= 7 4165
imp 4179 89
all 4180
imp 4181 89
+ 4170 5
= 4183 552
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4182 4188
imp 4189 89
imp 4190 1002
imp 4178 4191
* 214 552
s 4193
= 160 4194
imp 4195 89
all 4196
imp 4197 89
* 4194 1
+ 4199 17
= 4200 569
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
= 7 4194
imp 4208 89
all 4209
imp 4210 89
+ 4199 5
= 4212 569
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 104
imp 4207 4220
all 4221
= 240 643
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 238 4227
imp 4228 89
= 252 643
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 251 4234
imp 4235 89
imp 4236 104
imp 4229 4237
all 4238
all 4239
spec 264 127 1126
spec 4240 266 4241
spec 4222 5 4242
spec 4192 1 4243
* 1 4165
+ 4245 5
= 552 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4182 4251
imp 4252 89
imp 4253 4190
* 159 552
s 4255
= 7 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 5
= 569 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
* 4256 1
+ 4270 5
= 4271 569
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4260 4276
imp 4277 89
imp 4269 4278
all 4279
= 643 273
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 271 4285
imp 4286 89
= 282 643
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 271 4292
imp 4293 89
imp 4287 4294
all 4295
all 4296
spec 293 127 1126
spec 4297 112 4298
spec 4280 17 4299
spec 4254 5 4300
mp 309 4301 1126
mp 4163 4244 4302
spec 4254 1 4300
mp 321 4304 1126
mp 4155 4303 4305
intro 4306
intro 4307
gen 4308
gen 4309
gen 4310
gen 4311
gen 4312
mp 328 4146 4313
intro 4314
mp 271 1126 1126
intro 4316
intro 4317
mp 279 1126 4318
intro 4319
dne 4320
mp 271 1126 4321
mp 277 1126 1126
intro 4323
intro 4324
mp 279 1126 4325
intro 4326
dne 4327
spec 4158 1 1126
* 296 5
+ 4330 17
= 4331 1
subst 2564 127 273 1126 2566
= 4331 42
= 4147 301
spec 66 267 1126
spec 4335 1 4336
refl 282
law 4338
subst 4334 281 272 4337 4339
subst 4332 273 127 4333 4340
mp 283 4329 4341
intro 4342
mp 4160 1126 4343
intro 4344
gen 4345
mp 276 4328 4346
intro 4347
dne 4348
mp 286 4322 4349
intro 4350
intro 4351
gen 4352
gen 4353
gen 4354
gen 4355
mp 294 4315 4356
intro 4357
imp 224 89
all 4359
+ 219 17
= 220 4361
= 2716 750
imp 4363 2558
= 2734 13
= 213 5
imp 4365 4366
all 4367
spec 46 112 1126
spec 4368 17 4369
spec 4364 219 4370
* 214 17
+ 4372 127
= 4373 1
* 214 1
+ 4375 112
+ 4372 112
= 4376 4377
= 1 17
= 8 112
imp 4380 89
all 4381
imp 4382 89
imp 4383 1002
imp 121 4384
spec 202 5 1126
spec 4385 1 4386
= 346 214
imp 4388 89
all 4389
imp 4390 89
= 212 553
imp 4392 89
all 4393
imp 4394 89
+ 784 112
= 4396 552
+ 4375 127
= 4398 552
imp 4399 187
imp 4397 4400
imp 4395 4401
= 1946 659
imp 4403 89
all 4404
imp 4405 89
+ 554 127
= 4407 569
* 553 1
+ 4409 213
= 4410 569
imp 4411 187
imp 4408 4412
imp 4406 4413
all 4414
= 2571 1244
imp 4416 89
all 4417
imp 4418 89
+ 1143 213
= 4420 643
* 659 1
+ 4422 17
= 4423 643
imp 4424 187
imp 4421 4425
imp 4419 4426
all 4427
all 4428
= 212 381
imp 4430 89
all 4431
imp 4432 89
+ 1317 112
= 4434 380
* 1244 1
+ 4436 17
= 4437 380
imp 4438 187
imp 4435 4439
imp 4433 4440
all 4441
all 4442
all 4443
= 220 363
= 223 363
imp 4446 187
imp 4445 4447
imp 218 4448
all 4449
all 4450
all 4451
all 4452
spec 232 213 1126
spec 4453 127 4454
spec 4444 17 4455
spec 4429 112 4456
spec 4415 1 4457
spec 4402 5 4458
mp 4391 4459 1126
mp 224 4460 1126
mp 221 4461 1126
mp 108 4387 4462
= 1946 553
imp 4464 89
all 4465
imp 4466 89
= 4373 552
= 4376 552
imp 4469 4383
imp 4468 4470
imp 4467 4471
= 2571 659
imp 4473 89
all 4474
imp 4475 89
+ 554 213
= 4477 569
+ 4409 127
= 4479 569
imp 4480 187
imp 4478 4481
imp 4476 4482
all 4483
= 2595 1244
imp 4485 89
all 4486
imp 4487 89
+ 1143 552
= 4489 643
imp 4490 4425
imp 4488 4491
all 4492
all 4493
spec 4444 112 4455
spec 4494 17 4495
spec 4484 5 4496
spec 4472 1 4497
mp 218 4498 1126
mp 221 4499 1126
mp 224 4500 1126
mp 187 4463 4501
refl 5
law 4503
subst 4379 5 1 4502 4504
subst 1003 1 5 4505 1133
refl 4361
law 4507
subst 4378 5 1 4506 4508
= 1 4396
refl 223
law 4511
subst 4510 223 213 1126 4512
subst 2560 223 4361 4509 4513
subst 4374 213 4361 4514 1126
mp 4362 4371 4515
mp 1877 1126 4516
intro 4517
gen 4518
mp 4360 1126 4519
intro 4520
dne 4521
mp 37 1126 4522
intro 4523
gen 4524
mp 243 1126 4525
intro 4526
dne 4527
intro 4528
mp 256 1126 1126
intro 4530
intro 4531
mp 258 1126 4532
intro 4533
dne 4534
mp 256 4529 4535
intro 4536
mp 251 1126 1126
intro 4538
intro 4539
mp 258 1126 4540
intro 4541
dne 4542
mp 251 4537 4543
intro 4544
mp 259 4545 1126
intro 4546
mp 244 1126 1126
intro 4548
intro 4549
mp 246 1126 4550
intro 4551
dne 4552
mp 244 4547 4553
intro 4554
mp 238 1126 1126
intro 4556
intro 4557
mp 246 1126 4558
intro 4559
dne 4560
mp 238 4555 4561
intro 4562
mp 247 4563 1126
intro 4564
intro 4565
gen 4566
gen 4567
gen 4568
gen 4569
mp 265 4358 4570
intro 4571
s 4373
+ 4573 1
= 4574 4373
imp 4575 89
all 4576
imp 4577 89
spec 172 220 1126
+ 4396 1
= 4580 4373
imp 4581 89
all 4582
imp 4583 89
= 4574 4396
imp 4585 89
all 4586
imp 4587 89
+ 3476 213
s 4589
+ 4590 1
* 553 17
+ 4592 127
= 4591 4593
imp 4594 89
all 4595
imp 4596 89
+ 4593 1
= 4598 5
imp 4599 89
all 4600
imp 4601 89
= 4591 5
imp 4603 89
all 4604
imp 4605 89
imp 4602 4606
imp 4597 4607
* 659 127
+ 4609 552
s 4610
+ 4611 1
= 4612 17
imp 4613 89
all 4614
imp 4615 89
= 4612 5
imp 4617 89
all 4618
imp 4619 89
imp 108 4620
imp 4616 4621
all 4622
s 220
spec 125 4624 1126
spec 4623 223 4625
spec 4608 220 4626
+ 4372 214
+ 4628 1
= 4629 4396
imp 4630 89
all 4631
imp 4632 89
= 4574 4628
imp 4634 89
all 4635
imp 4636 89
+ 3476 553
= 4591 4638
imp 4639 89
all 4640
imp 4641 89
+ 4638 1
= 4643 5
imp 4644 89
all 4645
imp 4646 89
imp 4647 4606
imp 4642 4648
+ 219 211
spec 4623 4650 4625
spec 4649 223 4651
+ 4372 211
+ 4653 1
= 4654 4628
imp 4655 89
all 4656
imp 4657 89
= 4574 4653
imp 4659 89
all 4660
imp 4661 89
+ 3476 214
= 4591 4663
imp 4664 89
all 4665
imp 4666 89
+ 4663 1
= 4668 5
imp 4669 89
all 4670
imp 4671 89
imp 4672 4606
imp 4667 4673
+ 219 234
spec 4623 4675 4625
spec 4674 4650 4676
= 4624 4675
= 4573 1
imp 4679 4606
spec 110 4624 1126
spec 4680 4675 4681
= 1 4653
addS 219 112
law 4684
refl 4675
law 4686
subst 4683 4675 4624 4685 4687
mp 4678 4682 4688
mp 4662 4677 4689
+ 4372 1
= 4691 4372
imp 4692 89
all 4693
imp 4694 89
+ 3476 1
= 4696 3476
imp 4697 89
all 4698
imp 4699 89
= 1946 5
imp 4701 89
all 4702
imp 4703 89
+ 3476 5
= 4668 4705
imp 4706 89
all 4707
imp 4708 89
imp 4704 4709
imp 4700 4710
+ 4609 1
= 4712 4609
imp 4713 89
all 4714
imp 4715 89
+ 4609 17
+ 4717 1
+ 4609 5
= 4718 4719
imp 4720 89
all 4721
imp 4722 89
imp 108 4723
imp 4716 4724
all 4725
* 1244 213
+ 4727 1
= 4728 112
imp 4729 89
all 4730
imp 4731 89
+ 4727 17
+ 4733 1
= 4734 135
imp 4735 89
all 4736
imp 4737 89
imp 108 4738
imp 4732 4739
all 4740
all 4741
spec 144 219 1126
spec 4742 219 4743
spec 4726 234 4744
spec 4711 211 4745
spec 92 219 1126
mp 4695 4746 4747
mp 218 4748 1126
mp 4658 4690 4749
mp 4637 4652 4750
+ 784 1
= 4752 4396
imp 4753 89
all 4754
imp 4755 89
= 4629 784
imp 4757 89
all 4758
imp 4759 89
= 4643 4592
imp 4761 89
all 4762
imp 4763 89
+ 4592 1
= 4765 5
imp 4766 89
all 4767
imp 4768 89
imp 4769 4647
imp 4764 4770
+ 4609 659
+ 4772 1
= 4773 17
imp 4774 89
all 4775
imp 4776 89
= 4773 5
imp 4778 89
all 4779
imp 4780 89
imp 108 4781
imp 4777 4782
all 4783
spec 125 4650 1126
spec 4784 222 4785
spec 4771 223 4786
* 214 159
+ 4788 1
= 4789 784
imp 4790 89
all 4791
imp 4792 89
= 4629 4788
imp 4794 89
all 4795
imp 4796 89
* 553 234
= 4643 4798
imp 4799 89
all 4800
imp 4801 89
+ 4798 1
= 4803 5
imp 4804 89
all 4805
imp 4806 89
imp 4807 4647
imp 4802 4808
* 211 6
spec 4784 4810 4785
spec 4809 222 4811
= 4650 4810
= 4628 1
imp 4814 4647
spec 110 4650 1126
spec 4815 4810 4816
= 1 4788
mulS 211 5
law 4819
refl 4810
law 4821
subst 4818 4810 4650 4820 4822
mp 4813 4817 4823
mp 4797 4812 4824
= 1946 214
imp 4826 89
all 4827
imp 4828 89
= 2571 553
imp 4830 89
all 4831
imp 4832 89
= 4803 554
imp 4834 89
all 4835
imp 4836 89
imp 3777 4837
imp 4833 4838
= 2595 659
imp 4840 89
all 4841
imp 4842 89
* 659 17
+ 4844 1
= 4845 1143
imp 4846 89
all 4847
imp 4848 89
imp 108 4849
imp 4843 4850
all 4851
+ 1244 1
= 4853 112
imp 4854 89
all 4855
imp 4856 89
* 1244 17
+ 4858 1
= 4859 148
imp 4860 89
all 4861
imp 4862 89
imp 108 4863
imp 4857 4864
all 4865
all 4866
spec 157 211 1126
spec 4867 211 4868
spec 4852 6 4869
spec 4839 1 4870
spec 92 211 1126
mp 4829 4871 4872
mp 195 4873 1126
mp 4793 4825 4874
mp 4760 4787 4875
= 223 223
spec 4754 17 1126
mp 4877 4878 4512
intro 4879
mp 4756 4876 4880
mp 4633 4751 4881
mp 4588 4627 4882
= 223 220
= 4396 1
imp 4885 4602
spec 110 223 1126
spec 4886 220 4887
= 1 4373
refl 220
law 4890
subst 4889 220 213 1126 4891
subst 4885 213 220 4892 1126
mp 4884 4888 4893
mp 4584 4883 4894
mp 4578 4579 4895
intro 4896
imp 187 89
spec 209 1 1126
spec 208 5 4899
mp 4898 4900 1126
mp 195 4897 4901
intro 4902
dne 4903
intro 4904
intro 4905
intro 4906
gen 4907
gen 4908
gen 4909
gen 4910
gen 4911
gen 4912
mp 233 4572 4913
intro 4914
imp 1003 89
spec 198 1 1126
spec 197 5 4917
imp 121 89
imp 4919 4383
spec 189 5 1126
spec 4920 1 4921
mp 183 4922 1126
mp 187 4918 4923
imp 1002 121
spec 110 5 1126
spec 4925 1 4926
subst 1003 1 5 1126 1133
mp 104 4927 4928
mp 108 1126 4929
intro 4930
mp 4916 4924 4931
intro 4932
gen 4933
gen 4934
mp 210 4915 4935
intro 4936
= 160 17
imp 4938 89
all 4939
imp 4940 89
spec 172 5 1126
= 212 17
imp 4943 89
all 4944
imp 4945 89
= 212 5
imp 4947 89
all 4948
imp 4949 89
imp 108 4950
imp 4946 4951
all 4952
spec 125 6 1126
spec 4953 1 4954
spec 3779 5 4955
imp 1002 89
imp 4957 3777
imp 121 4958
spec 198 5 1126
spec 4959 1 4960
mp 108 4961 1126
mp 191 4962 1126
mp 195 4956 4963
mp 187 4964 1126
mp 4941 4942 4965
intro 4966
dne 4967
intro 4968
intro 4969
gen 4970
gen 4971
mp 203 4937 4972
intro 4973
spec 181 1 1126
mp 175 4975 1126
= 212 112
imp 4977 89
all 4978
imp 4979 89
spec 4978 1 1126
+ 211 5
= 4982 1
= 1 133
refl 135
law 4985
subst 4984 135 17 1126 4986
subst 2712 17 135 4987 2897
= 4982 128
subst 4379 5 176 1126 4504
+ 51 750
+ 112 176
+ 127 6
= 1 4993
= 4993 1
+ 51 1
+ 112 4996
+ 51 5
+ 127 4998
= 4999 1
+ 51 113
+ 51 3043
= 5002 4996
= 128 2716
spec 15 112 1126
spec 5004 1 5005
refl 5001
law 5007
subst 5003 113 750 5006 5008
+ 127 4996
+ 51 128
= 5010 5011
+ 213 8
+ 5 3046
= 5013 5014
all 5015
spec 34 112 1126
spec 5016 51 5017
spec 5012 1 5018
subst 5000 5001 4991 5009 5019
= 4993 128
= 6 1
+ 1 51
spec 15 1 1126
spec 14 51 5024
+ 5 51
= 1 5026
= 5026 1
+ 1 0
s 5029
+ 5 0
s 5031
= 5032 176
add0 1
law 5034
refl 5030
law 5036
subst 5033 5029 1 5035 5037
addS 1 0
law 5039
subst 5028 5030 176 5038 5040
refl 5023
law 5042
subst 5027 5023 176 5041 5043
subst 5022 5023 4996 5025 5044
refl 4992
law 5046
subst 5021 176 4996 5045 5047
subst 4995 4997 4991 5020 5048
subst 4994 4992 4991 5049 5047
+ 51 112
+ 5051 1
+ 51 127
+ 5053 5
= 5054 1
+ 5053 1
= 5056 5011
+ 4998 1
+ 51 8
= 5058 5059
all 5060
spec 23 51 1126
spec 5061 112 5062
spec 5057 1 5063
subst 5055 5001 4991 5009 5064
= 4982 13
= 211 1
+ 112 51
spec 5004 51 5005
+ 127 51
= 1 5070
= 5070 1
+ 112 0
s 5073
+ 127 0
s 5075
= 5076 176
add0 112
law 5078
refl 5074
law 5080
subst 5077 5073 112 5079 5081
addS 112 0
law 5083
subst 5072 5074 234 5082 5084
refl 5068
law 5086
subst 5071 5068 234 5085 5087
subst 5067 5068 5051 5069 5088
refl 346
law 5090
subst 5066 234 5051 5089 5091
subst 4983 5052 4991 5065 5092
subst 4983 4991 4992 5050 5093
subst 4989 176 5 4990 5094
subst 4983 135 17 4988 5095
mp 3770 4981 5096
intro 5097
mp 4980 1126 5098
intro 5099
gen 5100
mp 179 4976 5101
intro 5102
dne 5103
mp 3773 1126 5104
intro 5105
= 112 113
subst 1003 1 0 1126 1133
= 1 5073
+ 17 0
add0 17
law 5111
refl 5110
law 5113
subst 5109 5110 17 5112 5114
subst 5107 0 1 5108 5115
subst 2749 25 5 1126 5116
mp 37 1126 5117
intro 5118
dne 5119
mp 3773 1126 5120
intro 5121
mp 175 5106 5122
intro 5123
dne 5124
mp 3773 1126 5125
intro 5126
gen 5127
mp 107 1126 5128
intro 5129
dne 5130
intro 5131
intro 5132
gen 5133
gen 5134
mp 199 4974 5135
intro 5136
imp 195 89
= 8 159
imp 5139 89
all 5140
imp 5141 89
imp 5138 5142
all 5143
imp 189 5144
all 5145
imp 97 89
= 8 0
imp 5148 89
all 5149
imp 5150 89
imp 5147 5151
all 5152
ind 189
spec 97 1 1126
mp 97 1126 5155
intro 5156
dne 5157
intro 5158
gen 5159
mp 5153 5154 5160
= 25 234
imp 5162 89
all 5163
imp 5164 89
= 8 211
imp 5166 89
all 5167
imp 5168 89
spec 166 1 1126
spec 165 17 5170
imp 3377 89
imp 5172 3381
spec 5173 1 1126
= 212 6
imp 5175 89
all 5176
imp 5177 89
imp 3377 5178
spec 166 17 1126
spec 5179 1 5180
mp 121 5181 1126
subst 4950 176 5 4990 5182
mp 3773 1126 5183
intro 5184
mp 4919 5174 5185
mp 4383 5171 5186
subst 5169 176 5 4990 5187
mp 5165 1126 5188
intro 5189
gen 5190
mp 179 4976 5191
intro 5192
dne 5193
mp 5142 1126 5194
intro 5195
= 8 234
imp 5197 89
all 5198
imp 5199 89
spec 97 6 1126
subst 5200 0 1 5108 5201
mp 5142 1126 5202
intro 5203
mp 175 5196 5204
intro 5205
dne 5206
intro 5207
gen 5208
intro 5209
gen 5210
mp 5146 5161 5211
mp 190 5137 5212
intro 5213
= 176 0
imp 5215 89
= 6 176
imp 5217 89
all 5218
imp 5219 89
imp 5216 5220
imp 181 5221
all 5222
= 0 0
imp 5224 89
= 0 176
imp 5226 89
all 5227
imp 5228 89
imp 5225 5229
ind 181
refl 0
law 5232
mp 5224 1126 5233
intro 5234
dne 5235
intro 5236
mp 5230 5231 5237
= 176 176
spec 5218 1 1126
refl 176
law 5241
mp 5239 5240 5242
intro 5243
intro 5244
intro 5245
gen 5246
mp 5223 5238 5247
mp 182 5214 5248
intro 5249
nz 1
law 5251
+ 5 176
= 5253 5031
+ 1 6
= 5255 5029
= 6 0
imp 5256 5257
+ 1 159
= 5259 13
= 159 5
imp 5260 5261
all 5262
spec 46 176 1126
spec 5263 0 5264
spec 5258 5 5265
+ 17 6
= 5267 1
+ 159 5
= 5269 1
= 1 5110
add0 5
law 5272
refl 5031
law 5274
subst 5271 5031 5 5273 5275
subst 5270 5 5031 5276 1126
+ 51 13
= 1 5269
+ 51 17
+ 5280 5
= 5281 1
+ 51 18
= 5283 4996
= 25 42
spec 15 5 1126
spec 5285 1 5286
refl 5059
law 5288
subst 5284 8 13 5287 5289
+ 5280 1
+ 51 25
= 5291 5292
spec 5061 5 5062
spec 5293 1 5294
subst 5282 5059 5278 5290 5295
= 5269 13
= 159 1
spec 5285 51 5286
+ 17 51
= 1 5300
= 5300 1
s 5110
= 5303 176
refl 5032
law 5305
subst 5304 5031 5 5273 5306
addS 5 0
law 5308
subst 5302 5032 6 5307 5309
refl 5026
law 5311
subst 5301 5026 6 5310 5312
subst 5298 5026 4998 5299 5313
refl 7
law 5315
subst 5297 6 4998 5314 5316
subst 5270 5058 5278 5296 5317
subst 5279 7 5278 5318 5316
+ 5 4996
+ 17 4998
= 5321 1
+ 17 4996
= 5323 5292
+ 112 8
+ 5 113
= 5325 5326
all 5327
spec 34 5 1126
spec 5328 51 5329
spec 5324 1 5330
subst 5322 5059 5278 5290 5331
= 5267 25
refl 5253
law 5334
subst 5333 176 4996 5045 5335
subst 5268 5320 5278 5332 5336
subst 5268 5278 7 5319 5337
subst 5268 7 5031 5277 5338
mp 5254 5266 5339
mp 5215 5252 5340
mp 89 1126 5341
intro 5342
gen 5343
mp 170 1126 5344
intro 5345
dne 5346
intro 5347
gen 5348
mp 173 5250 5349
intro 5350
= 346 159
imp 5352 89
all 5353
imp 5354 89
spec 5353 1 1126
+ 234 5
= 5357 176
subst 3351 25 5 1126 3353
subst 4379 5 25 5359 4504
= 5357 1
+ 51 42
s 25
s 135
= 1 5364
= 5364 1
+ 42 51
+ 747 51
= 5368 1
+ 1 5280
= 5320 5059
spec 34 1 1126
spec 33 51 5372
spec 5371 17 5373
+ 1 5300
+ 5 5068
= 5376 8
= 113 750
spec 15 17 1126
spec 5378 51 5379
refl 5375
law 5381
subst 5377 5300 5280 5380 5382
+ 747 1
= 5384 5326
spec 23 1 1126
spec 22 17 5386
spec 5385 51 5387
subst 5369 5375 5370 5383 5388
subst 5369 5370 5362 5374 5389
s 42
= 1 5368
+ 42 0
s 5393
+ 747 0
s 5395
= 5396 176
add0 42
law 5398
refl 5394
law 5400
subst 5397 5393 42 5399 5401
addS 42 0
law 5403
subst 5369 5394 5391 5402 5404
refl 5367
law 5406
subst 5392 5367 5391 5405 5407
= 5364 176
spec 5378 1 5379
refl 5363
law 5411
subst 5409 25 42 5410 5412
subst 5366 5391 5367 5408 5413
subst 5366 5367 5362 5390 5414
subst 5365 5363 5362 5415 5412
+ 5051 5
= 5417 1
+ 51 135
= 5419 4996
refl 5292
law 5421
subst 5420 25 42 5410 5422
= 5052 5001
spec 5061 17 5062
spec 5424 1 5425
subst 5418 5292 5362 5423 5426
= 5357 13
= 234 1
= 1 5068
= 5068 1
= 5074 176
refl 5303
law 5433
subst 5432 5110 17 5112 5434
addS 17 0
law 5436
subst 5431 5303 159 5435 5437
refl 5300
law 5439
subst 5430 5300 159 5438 5440
subst 5429 5300 5280 5380 5441
refl 160
law 5443
subst 5428 159 5280 5442 5444
subst 5361 5291 5362 5427 5445
subst 5361 5362 5363 5416 5446
subst 5358 25 5 5360 5447
mp 161 5356 5448
intro 5449
mp 5355 1126 5450
intro 5451
gen 5452
mp 107 1126 5453
intro 5454
dne 5455
intro 5456
gen 5457
gen 5458
mp 167 5351 5459
intro 5460
* 213 112
+ 5462 1
= 5463 146
imp 5464 89
all 5465
imp 5466 89
* 552 127
+ 5468 1
= 5469 5462
imp 5470 89
all 5471
imp 5472 89
* 5 112
* 127 1
+ 5474 5475
+ 5462 5476
= 5477 146
spec 5471 5476 1126
* 17 127
+ 5480 64
+ 5468 5481
= 5482 2568
+ 552 17
= 1 5484
refl 3040
law 5486
subst 5485 3040 127 1126 5487
subst 2564 127 3040 5488 2566
* 5484 5
+ 5480 5490
+ 5468 5491
* 5484 1
= 5492 5493
subst 2712 17 113 3411 2897
= 5492 1
* 1 213
* 112 213
+ 5474 5498
+ 5497 5499
+ 64 5500
* 3040 113
* 5484 3043
= 1 5503
= 5503 1
* 2731 750
+ 17 552
* 5507 2713
= 5508 1
+ 64 5474
+ 5497 5498
+ 5510 5511
* 5 17
+ 5513 5480
* 5 552
* 127 552
+ 5515 5516
+ 5514 5517
= 5518 1
+ 5474 5511
+ 64 5520
+ 5480 5517
+ 5513 5522
+ 5513 1
= 5523 5524
+ 5515 1
+ 5480 5526
+ 5480 1
+ 5515 5528
= 5527 5529
+ 5498 8
+ 5498 1
+ 5 5532
= 5531 5533
all 5534
spec 34 5474 1126
spec 5535 5497 5536
spec 5530 5498 5537
refl 5521
law 5539
subst 5525 5520 5500 5538 5540
+ 5514 1
+ 5513 5528
= 5542 5543
* 17 112
+ 5545 5
+ 5546 1
+ 5545 8
= 5547 5548
all 5549
spec 23 64 1126
spec 5550 5474 5551
spec 5544 5511 5552
subst 5519 5521 5501 5541 5553
* 5 750
* 213 750
+ 5555 5556
* 17 2713
* 552 2713
+ 5558 5559
= 5560 1
+ 5510 5556
+ 5514 5559
= 5563 5542
= 5559 1
* 213 1
+ 5566 5462
* 552 5
+ 5568 5468
= 5569 1
+ 5497 5462
+ 5515 5468
= 5572 5526
* 552 1
* 1 552
= 5574 5575
spec 66 213 1126
spec 5576 112 5577
refl 5571
law 5579
subst 5573 5462 5498 5578 5580
+ 1 5468
= 5569 5582
spec 5576 1 5577
refl 5567
law 5585
subst 5583 5566 5497 5584 5586
subst 5570 5571 5511 5581 5587
* 552 8
+ 5568 5574
= 5589 5590
* 569 8
* 569 5
* 569 1
+ 5593 5594
= 5592 5595
all 5596
spec 74 213 1126
spec 5597 1 5598
spec 5591 112 5599
subst 5565 5567 5511 5588 5600
refl 5562
law 5602
subst 5564 5556 5511 5601 5603
+ 1 5559
= 5560 5605
= 5558 1
+ 59 5474
+ 69 5480
+ 1 5480
= 5609 5610
* 1 17
= 70 5612
spec 66 5 1126
spec 5613 1 5614
refl 5608
law 5616
subst 5611 59 64 5615 5617
* 112 8
* 112 1
+ 148 5620
= 5619 5621
all 5622
spec 74 5 1126
spec 5623 1 5624
spec 72 112 5625
subst 5607 5608 5510 5618 5626
refl 5557
law 5628
subst 5606 5555 5510 5627 5629
subst 5561 5562 5512 5604 5630
* 5507 1
+ 70 5574
= 5632 5633
* 135 1
+ 5620 59
= 5635 5636
all 5637
spec 80 5 1126
spec 5638 213 5639
spec 5634 750 5640
subst 5509 5557 5512 5631 5641
subst 5509 5512 5501 5554 5642
* 2731 113
* 5507 3043
= 5645 5632
refl 5644
law 5647
subst 5646 113 750 5006 5648
* 1 3043
= 5503 5650
+ 1 552
= 3059 5652
spec 15 213 1126
spec 5653 5 5654
refl 5502
law 5656
subst 5651 3040 2731 5655 5657
subst 5505 5644 5506 5649 5658
subst 5505 5506 5501 5643 5659
subst 5504 5502 5501 5660 5657
+ 5497 5474
+ 64 5662
+ 5498 5663
+ 5515 5480
+ 5513 5665
+ 5516 5666
= 5667 1
+ 5498 5662
+ 64 5669
+ 5516 5665
+ 5513 5671
= 5672 5524
= 5671 1
+ 5498 5474
+ 5497 5675
+ 5516 5480
+ 5515 5677
= 5678 5526
+ 5516 1
+ 1 5516
= 5680 5681
spec 15 5498 1126
spec 5682 5474 5683
refl 5676
law 5685
subst 5679 5675 5499 5684 5686
+ 5516 5526
+ 5515 5680
= 5688 5689
* 213 569
+ 5691 8
+ 5691 1
+ 5 5693
= 5692 5694
all 5695
spec 34 5498 1126
spec 5696 5497 5697
spec 5690 5474 5698
subst 5674 5676 5500 5687 5699
refl 5670
law 5701
subst 5673 5669 5500 5700 5702
+ 5516 5524
+ 5513 5680
= 5704 5705
spec 5696 64 5697
spec 5706 5662 5707
subst 5668 5670 5501 5703 5708
* 3040 1
+ 5474 5710
+ 5498 5711
+ 5516 5491
= 5713 5680
= 5491 1
+ 64 5497
+ 5474 5716
+ 5513 5515
+ 5480 5718
= 5719 1
+ 5474 5497
+ 64 5721
+ 5480 5515
+ 5513 5723
= 5724 5524
= 5528 5610
spec 15 5474 1126
spec 5726 5497 5727
refl 5722
law 5729
subst 5725 5721 5662 5728 5730
+ 5480 5524
= 5732 5543
spec 5535 64 5536
spec 5733 5497 5734
subst 5720 5722 5663 5731 5735
= 5491 5528
= 5490 1
* 2731 1
* 5507 5
= 5740 1
+ 59 5566
+ 69 5568
= 5743 1
+ 64 5566
+ 5513 5568
= 5746 5524
refl 5745
law 5748
subst 5747 5566 5497 5584 5749
+ 1 5568
= 5743 5751
refl 5742
law 5753
subst 5752 59 64 5615 5754
subst 5744 5745 5716 5750 5755
spec 5634 1 5640
subst 5741 5742 5716 5756 5757
= 5490 64
refl 5710
law 5760
subst 5759 3040 2731 5655 5761
subst 5738 5739 5716 5758 5762
refl 5711
law 5764
subst 5737 5710 5716 5763 5765
subst 5715 5717 5663 5736 5766
refl 5712
law 5768
subst 5714 5711 5663 5767 5769
+ 1 5491
= 5492 5771
+ 5462 5711
refl 5773
law 5774
subst 5772 5462 5498 5578 5775
subst 5496 5712 5664 5770 5776
subst 5496 5664 5501 5709 5777
subst 5496 5501 5502 5661 5778
subst 5494 113 17 5495 5779
subst 5483 3040 127 5489 5780
mp 5478 5479 5781
intro 5782
mp 5473 1126 5783
intro 5784
gen 5785
mp 116 1126 5786
intro 5787
dne 5788
mp 5467 1126 5789
intro 5790
gen 5791
mp 131 1126 5792
intro 5793
dne 5794
intro 5795
intro 5796
gen 5797
gen 5798
gen 5799
gen 5800
mp 158 5461 5801
intro 5802
+ 213 112
+ 5804 1
= 5805 133
imp 5806 89
all 5807
imp 5808 89
+ 552 127
+ 5810 1
= 5811 5804
imp 5812 89
all 5813
imp 5814 89
+ 5804 8
= 5816 133
spec 5813 8 1126
+ 5810 18
= 5819 750
+ 5484 1
= 5819 5821
= 5819 1
+ 5 3024
+ 1 5824
+ 3040 113
+ 5484 3043
= 1 5827
= 5827 1
+ 2731 750
+ 5507 2713
= 5831 1
+ 1 3024
+ 5 5833
spec 5328 1 5329
spec 32 3024 5835
+ 213 750
+ 5 5837
+ 552 2713
+ 17 5839
= 5840 25
= 5839 1
+ 1 5804
+ 5 5810
= 5844 8
spec 5653 112 5654
refl 5843
law 5847
subst 5845 5804 3024 5846 5848
+ 552 8
+ 5 3059
= 5850 5851
+ 569 8
+ 5 3754
= 5853 5854
all 5855
spec 34 213 1126
spec 5856 1 5857
spec 5852 112 5858
subst 5842 5843 5833 5849 5859
refl 5838
law 5861
subst 5841 5837 5833 5860 5862
+ 5507 1
+ 17 3059
= 5864 5865
+ 135 1
= 5867 5325
all 5868
spec 23 5 1126
spec 5869 213 5870
spec 5866 750 5871
subst 5832 5838 5834 5863 5872
subst 5832 5834 5825 5836 5873
+ 2731 113
+ 5507 3043
= 5876 5864
refl 5875
law 5878
subst 5877 113 750 5006 5879
+ 1 3043
= 5827 5881
refl 5826
law 5883
subst 5882 3040 2731 5655 5884
subst 5829 5875 5830 5880 5885
subst 5829 5830 5825 5874 5886
subst 5828 5826 5825 5887 5884
+ 3024 13
+ 3030 397
= 5890 1
+ 1 2731
+ 112 5892
+ 5 5507
+ 127 5894
= 5895 1
+ 112 2731
+ 1 5897
+ 127 5507
+ 5 5899
= 5900 8
+ 127 25
+ 17 128
= 5902 5903
spec 5016 5 5017
spec 5904 213 5905
refl 5898
law 5907
subst 5901 5897 5824 5906 5908
+ 127 8
+ 5 128
= 5910 5911
spec 5016 1 5017
spec 5912 2731 5913
subst 5896 5898 5825 5909 5914
+ 213 13
+ 112 5916
+ 552 397
+ 127 5918
= 5919 128
= 5918 1
+ 1 3040
+ 5 5484
= 5923 8
refl 5922
law 5925
subst 5924 3040 2731 5655 5926
spec 5852 5 5858
subst 5921 5922 5892 5927 5928
refl 5917
law 5930
subst 5920 5916 5892 5929 5931
+ 3030 1
+ 127 3059
= 5933 5934
+ 3040 1
= 5936 5013
all 5937
spec 23 112 1126
spec 5938 213 5939
spec 5935 13 5940
subst 5891 5917 5893 5932 5941
subst 5891 5893 5825 5915 5942
+ 3024 8
+ 3030 18
= 5945 5933
refl 5944
law 5947
subst 5946 8 13 5287 5948
+ 1 18
= 5819 5950
refl 5816
law 5952
subst 5951 5804 3024 5846 5953
subst 5823 5944 5889 5949 5954
subst 5823 5889 5825 5943 5955
subst 5823 5825 5826 5888 5956
subst 5822 113 17 5495 5957
subst 5820 3040 127 5489 5958
mp 5817 5818 5959
intro 5960
mp 5815 1126 5961
intro 5962
gen 5963
mp 116 1126 5964
intro 5965
dne 5966
mp 5809 1126 5967
intro 5968
gen 5969
mp 131 1126 5970
intro 5971
dne 5972
intro 5973
intro 5974
gen 5975
gen 5976
gen 5977
gen 5978
mp 145 5803 5979
intro 5980
= 128 17
imp 5982 89
all 5983
imp 5984 89
= 3046 112
imp 5986 89
all 5987
imp 5988 89
= 5910 17
spec 5987 8 1126
+ 213 18
= 5992 1
= 5992 13
+ 213 17
= 1 5995
refl 3043
law 5997
subst 5996 3043 112 1126 5998
subst 2570 112 3043 5999 2709
+ 1 2713
+ 3043 1
+ 5995 5
= 1 6003
= 6003 1
+ 2713 1
+ 3027 5
= 6007 1
+ 5 2716
spec 32 127 5835
+ 17 3040
= 6011 25
= 3046 2734
spec 15 127 1126
spec 6013 1 6014
refl 5911
law 6016
subst 6012 128 2716 6015 6017
+ 3027 1
+ 17 3046
= 6019 6020
spec 5869 127 5870
spec 6021 1 6022
subst 6008 5911 6009 6018 6023
subst 6008 6009 6001 6010 6024
= 6003 13
spec 6013 5 6014
refl 6002
law 6028
subst 6026 3043 2713 6027 6029
subst 6005 6006 6001 6025 6030
subst 6004 6002 6001 6031 6029
+ 127 13
+ 213 397
= 6034 1
+ 5 5995
= 6036 8
refl 5881
law 6038
subst 6037 3043 2713 6027 6039
all 5852
spec 34 127 1126
spec 6041 1 6042
spec 5015 5 6043
subst 6035 5881 6001 6040 6044
= 5992 3046
refl 5910
law 6047
subst 6046 8 13 5287 6048
subst 5993 6033 6001 6045 6049
subst 5993 6001 6002 6032 6050
subst 5994 3043 112 6000 6051
subst 5993 113 17 5495 6052
mp 5990 5991 6053
intro 6054
mp 5989 1126 6055
intro 6056
gen 6057
mp 116 1126 6058
intro 6059
dne 6060
mp 5985 1126 6061
intro 6062
gen 6063
mp 116 1126 6064
intro 6065
dne 6066
intro 6067
intro 6068
gen 6069
gen 6070
gen 6071
mp 126 5981 6072
intro 6073
= 5031 1
spec 106 0 1126
= 5110 1
subst 6077 5 1 1126 5273
mp 6075 6076 6078
intro 6079
intro 6080
gen 6081
gen 6082
mp 111 6074 6083
intro 6084
= 5023 176
spec 100 51 1126
= 1 6
subst 6088 176 4996 5045 5242
subst 5028 4996 176 6089 5025
mp 6086 6087 6090
intro 6091
gen 6092
mp 103 6085 6093
intro 6094
spec 95 1 1126
spec 3 1 1126
mp 3 6096 6097
intro 6098
gen 6099
mp 98 6095 6100
intro 6101
= 5029 1
spec 90 0 1126
mp 6103 6104 5035
intro 6105
gen 6106
mp 93 6102 6107
intro 6108
* 69 176
* 5 176
* 17 6111
= 6110 6112
imp 84 6113
all 6114
* 59 0
* 1 0
* 5 6117
= 6116 6118
ind 84
* 69 0
= 6121 1
= 0 1
* 5 0
* 17 0
= 6125 70
= 1 6124
mul0 1
law 6128
refl 6117
law 6130
subst 6127 6117 0 6129 6131
refl 6124
law 6133
subst 6126 0 6117 6132 6134
= 1 6125
mul0 5
law 6137
subst 6136 6124 0 6138 6134
subst 6123 6124 6118 6135 6139
mul0 59
law 6141
subst 6122 0 6118 6140 6142
mp 6119 6120 6143
* 2561 6
= 6145 1
+ 82 69
* 2561 5
+ 6148 2561
= 6149 1
+ 83 69
* 112 69
+ 6152 2561
= 6153 1
+ 59 5
* 17 6155
+ 69 17
* 112 6157
= 6158 5620
* 17 6
= 1 6160
mulS 5 1
law 6162
refl 6111
law 6164
subst 6161 6111 6155 6163 6165
refl 6156
law 6167
subst 6159 6155 6111 6166 6168
= 1 6158
+ 69 1
* 112 6171
+ 6152 5620
= 6172 6173
* 127 8
* 127 5
+ 6176 5475
= 6175 6177
all 6178
spec 74 17 1126
spec 6179 59 6180
spec 6174 5 6181
subst 6170 6156 6151 6182 6168
subst 6154 6156 6112 6169 6183
+ 1 2561
= 6149 6185
refl 6147
law 6187
subst 6186 82 83 1126 6188
subst 6150 6151 6112 6184 6189
mulS 69 1
law 6191
subst 6146 6147 6112 6190 6192
intro 6193
gen 6194
mp 6115 6144 6195
gen 6196
gen 6197
mp 87 6109 6198
intro 6199
* 3349 5
= 6201 1
* 1 18
* 5 3349
= 6204 1
+ 5612 64
+ 5474 5513
= 6207 1
+ 70 64
+ 148 5513
+ 148 1
= 6210 6211
spec 66 1 1126
spec 65 5 6213
refl 6209
law 6215
subst 6212 64 59 6214 6216
+ 1 5513
= 6207 6218
spec 65 17 6213
refl 6206
law 6221
subst 6219 5612 70 6220 6222
subst 6208 6209 77 6217 6223
* 5 113
+ 5474 59
= 6225 6226
spec 74 1 1126
spec 73 17 6228
spec 6227 5 6229
subst 6205 6206 77 6224 6230
* 3349 1
* 1 3349
= 6232 6233
spec 66 18 1126
spec 6234 1 6235
subst 6202 6203 77 6231 6236
gen 6237
gen 6238
gen 6239
mp 81 6200 6240
intro 6241
* 17 5253
* 17 176
+ 69 6244
= 6243 6245
imp 72 6246
all 6247
* 5 5029
+ 59 6124
= 6249 6250
ind 72
* 17 5031
= 6253 1
= 69 1
+ 59 0
+ 69 0
= 6257 6171
refl 6256
law 6259
subst 6258 0 6124 6139 6260
= 1 6257
add0 59
law 6263
subst 6262 6256 59 6264 6260
subst 6255 6256 6250 6261 6265
= 6253 70
refl 6249
law 6268
subst 6267 5029 1 5035 6269
subst 6254 59 6250 6266 6270
mp 6251 6252 6271
* 112 5267
= 6273 1
* 17 9
s 18
* 112 6276
= 6277 1
+ 68 17
* 112 18
+ 6280 112
= 6281 1
+ 71 17
+ 2561 148
+ 6284 112
= 6285 1
+ 70 17
+ 69 6287
+ 148 112
+ 2561 6289
+ 2561 1
= 6290 6291
* 112 6
= 1 6293
mulS 17 1
law 6295
refl 6244
law 6297
subst 6294 6244 6287 6296 6298
refl 6288
law 6300
subst 6292 6287 6244 6299 6301
+ 6284 1
+ 2561 6211
= 6303 6304
+ 2562 5
+ 6306 1
+ 2562 8
= 6307 6308
all 6309
spec 23 69 1126
spec 6310 70 6311
spec 6305 17 6312
subst 6286 6288 6245 6302 6313
= 6281 750
refl 6279
law 6316
subst 6315 68 71 1126 6317
subst 6282 6283 6245 6314 6318
mulS 17 8
law 6320
subst 6278 6279 6245 6319 6321
= 6273 5620
addS 5 1
law 6324
refl 6243
law 6326
subst 6323 5253 9 6325 6327
subst 6274 6275 6245 6322 6328
intro 6329
gen 6330
mp 6248 6272 6331
gen 6332
gen 6333
mp 75 6242 6334
intro 6335
* 176 5
= 6111 6337
imp 65 6338
all 6339
= 6117 48
ind 65
= 6124 1
* 0 5
= 1 6344
spec 49 1 1126
refl 48
law 6347
subst 6345 48 0 6346 6348
subst 6343 0 48 6349 6129
mp 6341 6342 6350
= 6160 1
= 6157 1
+ 64 5
* 6 17
= 1 6355
spec 62 1 1126
spec 61 5 6357
refl 6337
law 6359
subst 6356 6337 6354 6358 6360
= 6157 42
refl 6155
law 6363
subst 6362 59 64 1126 6364
subst 6353 6354 6337 6361 6365
subst 6352 6155 6337 6366 6163
intro 6367
gen 6368
mp 6340 6351 6369
gen 6370
mp 67 6336 6371
intro 6372
* 6 176
+ 6111 176
= 6374 6375
imp 61 6376
all 6377
* 176 0
+ 6117 0
= 6379 6380
ind 61
* 6 0
= 6383 1
+ 6124 0
= 1 6385
add0 6117
law 6387
refl 6380
law 6389
subst 6386 6380 6117 6388 6390
subst 6123 6117 6380 6391 6132
mul0 176
law 6393
subst 6384 0 6380 6392 6394
mp 6381 6382 6395
* 159 6
= 6397 1
+ 58 6
* 159 5
+ 6400 159
= 6401 1
+ 60 6
+ 69 5
+ 6404 159
= 6405 1
+ 60 5
s 6407
+ 6404 17
s 6409
= 6410 1
+ 6155 1
s 6412
+ 6157 5
s 6414
= 6415 1
+ 6155 176
+ 6157 6
= 6418 5255
refl 6417
law 6420
subst 6419 6155 6111 6166 6421
= 1 6418
addS 6155 1
law 6424
subst 6423 6417 6413 6425 6421
subst 6416 6417 6375 6422 6426
= 6410 176
+ 6404 1
+ 6171 5
= 6429 6430
+ 2561 5
+ 6432 1
+ 6291 5
= 6433 6434
all 6435
spec 29 59 1126
spec 6436 1 6437
spec 6431 5 6438
refl 6408
law 6440
subst 6428 6407 6412 6439 6441
subst 6411 6413 6375 6427 6442
addS 60 5
law 6444
subst 6406 6408 6375 6443 6445
= 6401 5259
refl 6399
law 6448
subst 6447 58 60 1126 6449
subst 6402 6403 6375 6446 6450
mulS 6 1
law 6452
subst 6398 6399 6375 6451 6453
intro 6454
gen 6455
mp 6378 6396 6456
gen 6457
mp 63 6373 6458
intro 6459
* 51 176
= 6461 176
imp 56 6462
all 6463
* 51 0
= 6465 0
ind 56
mul0 51
law 6468
mp 6466 6467 6469
* 51 6
= 6471 1
+ 55 51
+ 331 51
= 6474 1
+ 55 0
s 6476
+ 331 0
s 6478
= 6479 1
s 55
= 332 176
refl 6481
law 6483
subst 6482 55 1 1126 6484
= 6479 176
add0 55
law 6487
refl 6477
law 6489
subst 6486 6476 55 6488 6490
subst 6480 6481 176 6485 6491
addS 55 0
law 6493
subst 6475 6477 176 6492 6494
mulS 51 1
law 6496
subst 6472 6473 176 6495 6497
intro 6498
gen 6499
mp 6464 6470 6500
mp 57 6460 6501
intro 6502
* 5 51
= 6504 1
+ 6117 1
+ 6124 5
= 6507 1
= 6507 13
refl 6506
law 6510
subst 6509 6117 0 6129 6511
subst 6508 2 1 6097 6512
mulS 1 0
law 6514
subst 6505 6506 1 6513 6515
gen 6516
mp 54 6503 6517
intro 6518
* 0 176
= 6520 0
imp 49 6521
all 6522
* 0 0
= 6524 0
ind 49
mul0 0
law 6527
mp 6525 6526 6528
* 0 6
= 6530 1
+ 48 0
+ 6344 0
= 6533 1
add0 48
law 6535
subst 6534 48 0 1126 6536
mulS 0 1
law 6538
subst 6531 6532 0 6537 6539
intro 6540
gen 6541
mp 6523 6529 6542
mp 50 6519 6543
intro 6544
= 113 25
imp 6546 1877
= 128 8
= 127 5
imp 6548 6549
all 6550
spec 40 17 1126
spec 6551 5 6552
spec 6547 1 6553
spec 14 5 5024
subst 748 13 8 6555 1126
subst 3363 42 8 6556 5410
mp 36 6554 6557
intro 6558
gen 6559
gen 6560
gen 6561
mp 47 6545 6562
intro 6563
+ 17 176
= 6565 5253
imp 6566 37
imp 38 6567
all 6568
= 5031 5029
imp 6570 104
ind 38
subst 6077 5029 1 5035 1126
subst 1002 5031 1 6573 5276
intro 6574
mp 6571 6572 6575
= 5363 9
inj 25 8
law 6578
+ 112 6
= 6580 1
subst 6581 5253 9 6325 1126
= 1 6580
addS 17 1
law 6584
refl 6565
law 6586
subst 6583 6565 5363 6585 6587
subst 5366 6565 9 6582 6588
mp 6577 6579 6589
mp 36 1126 6590
intro 6591
intro 6592
gen 6593
mp 6569 6576 6594
gen 6595
gen 6596
mp 41 6564 6597
intro 6598
+ 112 18
= 6600 1
+ 3349 5
= 6602 1
+ 397 1
+ 17 112
+ 6605 1
+ 17 113
= 6606 6607
spec 5869 17 5870
spec 6608 1 6609
= 6602 13
spec 5378 5 5379
refl 19
law 6613
subst 6611 18 397 6612 6614
subst 6603 6604 31 6610 6615
= 1 6602
+ 3349 1
+ 112 25
= 6618 6619
= 6002 5910
all 6621
spec 23 17 1126
spec 6622 5 6623
spec 6620 1 6624
subst 6617 19 20 6625 6614
subst 6601 19 31 6616 6626
gen 6627
gen 6628
gen 6629
mp 35 6599 6630
intro 6631
+ 17 13
+ 135 17
= 1 6634
spec 6622 1 6623
spec 5868 5 6636
refl 26
law 6638
subst 6635 26 6633 6637 6639
= 6600 113
refl 20
law 6642
subst 6641 8 13 5287 6643
subst 6601 6633 26 6640 6644
subst 6603 20 26 6645 6625
gen 6646
gen 6647
gen 6648
mp 30 6632 6649
intro 6650
+ 18 176
+ 17 5253
= 6652 6653
imp 21 6654
all 6655
+ 8 0
+ 5 5029
= 6657 6658
ind 21
+ 18 0
= 6661 1
= 1 5031
refl 5029
law 6664
subst 6663 5029 1 5035 6665
refl 8
law 6667
subst 3341 1 5029 6666 6668
add0 8
law 6670
subst 6662 8 6658 6669 6671
mp 6659 6660 6672
+ 3349 6
= 6674 1
s 19
s 6602
= 6677 1
s 20
s 6600
= 6680 1
+ 17 9
+ 112 6276
= 6683 113
= 1 5267
subst 6685 5253 9 6325 5335
refl 6682
law 6687
subst 6684 9 5253 6686 6688
= 1 6683
addS 17 8
law 6691
subst 6690 6682 6679 6692 6688
subst 6681 6682 6653 6689 6693
= 6677 176
refl 6676
law 6696
subst 6695 19 20 1126 6697
subst 6678 6679 6653 6694 6698
addS 18 1
law 6700
subst 6675 6676 6653 6699 6701
intro 6702
gen 6703
mp 6656 6673 6704
gen 6705
gen 6706
mp 24 6651 6707
intro 6708
+ 176 5
= 5253 6710
imp 14 6711
all 6712
= 5029 2
ind 14
+ 0 5
= 1 6716
refl 2
law 6718
subst 6717 2 1 6097 6719
subst 6075 1 2 6720 5035
mp 6714 6715 6721
= 6276 1
s 13
+ 6 17
= 1 6725
spec 11 1 1126
spec 10 5 6727
refl 6710
law 6729
subst 6726 6710 6724 6728 6730
= 6276 176
refl 9
law 6733
subst 6732 8 13 1126 6734
subst 6723 6724 6710 6731 6735
subst 5268 9 6710 6736 6325
intro 6737
gen 6738
mp 6713 6722 6739
gen 6740
mp 16 6709 6741
intro 6742
+ 6 176
s 5253
= 6744 6745
imp 10 6746
all 6747
+ 176 0
= 6749 5030
ind 10
+ 6 0
= 6752 1
subst 5217 1 5029 6666 5242
add0 176
law 6755
subst 6753 176 5030 6754 6756
mp 6750 6751 6757
+ 159 6
= 6759 1
s 7
s 5269
= 6762 1
s 9
s 6276
= 6765 176
refl 6764
law 6767
subst 6766 9 5253 6686 6768
= 6762 176
refl 6761
law 6771
subst 6770 7 9 1126 6772
subst 6763 6764 6745 6769 6773
addS 6 1
law 6775
subst 6760 6761 6745 6774 6776
intro 6777
gen 6778
mp 6748 6758 6779
gen 6780
mp 12 6743 6781
intro 6782
+ 0 176
= 6784 176
imp 3 6785
all 6786
+ 0 0
= 6788 0
ind 3
add0 0
law 6791
mp 6789 6790 6792
+ 0 6
= 6794 1
s 2
s 6716
= 6797 176
refl 6796
law 6799
subst 6798 2 1 1126 6800
addS 0 1
law 6802
subst 6795 6796 176 6801 6803
intro 6804
gen 6805
mp 6787 6793 6806
mp 4 6783 6807"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)) → False)) → False) → False)) → False) → (((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)) → False)) → False) → False)) → False) → (((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)))) ∧ ((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)))) ∧ ((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → (n4 = n5))))))))) :=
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
