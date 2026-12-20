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
  peanis_table% "v n5
z
= 0 1
bot
imp 2 3
v n4
= 5 1
imp 6 3
v n3
= 8 1
imp 9 3
* 0 5
v n6
* 5 12
+ 11 13
* 12 0
+ 14 15
v n0
+ 16 17
* 15 5
= 18 19
imp 20 3
all 21
imp 22 3
* 12 8
s 24
+ 25 17
v n2
+ 8 27
v n1
+ 28 29
= 26 30
imp 31 3
all 32
imp 33 3
* 0 27
s 35
+ 36 17
= 37 30
imp 38 3
all 39
imp 40 3
* 5 29
s 42
+ 43 17
= 44 30
imp 45 3
all 46
imp 47 3
imp 48 3
imp 41 49
imp 34 50
imp 23 51
imp 10 52
imp 7 53
imp 4 54
all 55
all 56
all 57
all 58
all 59
all 60"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 8 6
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
+ 124 17
+ 130 1
+ 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
* 124 17
+ 143 1
* 109 5
= 144 145
imp 146 86
all 147
imp 148 86
imp 105 149
imp 129 150
all 151
all 152
all 153
all 154
= 7 5
imp 156 86
all 157
imp 158 86
imp 159 86
all 160
= 1 0
imp 162 86
s 1
= 5 164
imp 165 86
all 166
imp 167 86
imp 163 168
all 169
imp 101 86
s 17
+ 172 1
= 173 5
imp 174 86
all 175
imp 176 86
imp 171 177
imp 105 178
all 179
all 180
s 124
+ 182 1
= 183 109
imp 184 86
all 185
imp 186 86
s 130
+ 188 1
= 189 132
imp 190 86
all 191
imp 192 86
imp 105 193
imp 187 194
all 195
all 196
all 197
all 198
+ 51 1
= 200 17
imp 201 86
all 202
imp 203 86
s 143
+ 205 1
= 206 145
imp 207 86
all 208
imp 209 86
imp 105 210
imp 204 211
imp 187 212
all 213
all 214
all 215
all 216
= 200 5
imp 218 86
all 219
imp 220 86
= 200 66
imp 222 86
all 223
imp 224 86
imp 221 225
imp 204 226
all 227
all 228
v n6
* 230 109
v n5
* 232 124
* 231 233
* 232 17
* 124 230
* 235 236
+ 234 237
* 124 5
* 230 232
* 239 240
+ 238 241
s 242
+ 243 1
= 244 242
imp 245 86
all 246
imp 247 86
* 124 109
* 235 249
* 109 232
* 239 251
+ 250 252
* 109 1
* 254 233
+ 253 255
hyp
spec 160 256 257
+ 109 17
+ 259 5
* 260 233
* 260 236
+ 261 262
* 260 240
+ 263 264
+ 265 1
= 266 242
imp 267 86
all 268
imp 269 86
= 244 265
imp 271 86
all 272
imp 273 86
v n7
* 275 124
* 276 240
* 232 275
* 231 278
+ 277 279
* 275 230
* 235 281
+ 280 282
s 283
+ 284 1
+ 124 109
+ 286 17
* 287 240
* 287 278
+ 288 289
* 287 281
+ 290 291
= 285 292
imp 293 86
all 294
imp 295 86
+ 292 1
= 297 5
imp 298 86
all 299
imp 300 86
= 285 5
imp 302 86
all 303
imp 304 86
imp 301 305
imp 296 306
v n8
* 308 232
* 309 281
* 230 308
* 276 311
+ 310 312
* 308 275
* 231 314
+ 313 315
s 316
+ 317 1
= 318 17
imp 319 86
all 320
imp 321 86
= 318 5
imp 323 86
all 324
imp 325 86
imp 105 326
imp 322 327
all 328
* 19 249
* 19 251
+ 330 331
* 19 233
+ 332 333
s 256
spec 122 335 257
spec 329 334 336
spec 307 256 337
+ 241 1
= 339 264
imp 340 86
all 341
imp 342 86
s 238
+ 344 1
= 345 263
imp 346 86
all 347
imp 348 86
s 280
+ 350 1
= 351 290
imp 352 86
all 353
imp 354 86
+ 282 1
= 356 5
imp 357 86
all 358
imp 359 86
+ 290 5
= 285 361
imp 362 86
all 363
imp 364 86
imp 360 365
imp 355 366
s 313
+ 368 1
+ 232 124
+ 370 109
* 371 281
* 371 311
+ 372 373
= 369 374
imp 375 86
all 376
imp 377 86
+ 313 17
s 379
+ 380 1
+ 374 5
= 381 382
imp 383 86
all 384
imp 385 86
imp 105 386
imp 378 387
all 388
v n9
* 390 230
* 391 314
* 275 390
* 309 393
+ 392 394
s 395
+ 396 1
= 397 109
imp 398 86
all 399
imp 400 86
+ 395 17
s 402
+ 403 1
= 404 132
imp 405 86
all 406
imp 407 86
imp 105 408
imp 401 409
all 410
all 411
spec 198 253 257
spec 412 332 413
spec 389 255 414
spec 367 333 415
+ 237 1
= 417 262
imp 418 86
all 419
imp 420 86
s 234
+ 422 1
= 423 261
imp 424 86
all 425
imp 426 86
s 277
+ 428 1
= 429 288
imp 430 86
all 431
imp 432 86
+ 279 1
= 434 5
imp 435 86
all 436
imp 437 86
+ 288 5
= 351 439
imp 440 86
all 441
imp 442 86
imp 438 443
imp 433 444
s 310
+ 446 1
= 447 372
imp 448 86
all 449
imp 450 86
+ 310 17
s 452
+ 453 1
+ 372 5
= 454 455
imp 456 86
all 457
imp 458 86
imp 105 459
imp 451 460
all 461
s 392
+ 463 1
= 464 109
imp 465 86
all 466
imp 467 86
+ 392 17
s 469
+ 470 1
= 471 132
imp 472 86
all 473
imp 474 86
imp 105 475
imp 468 476
all 477
all 478
spec 198 250 257
spec 479 330 480
spec 462 252 481
spec 445 331 482
+ 233 1
= 484 233
imp 485 86
all 486
imp 487 86
= 200 233
imp 489 86
all 490
imp 491 86
s 231
+ 493 1
= 494 260
imp 495 86
all 496
imp 497 86
s 276
+ 499 1
= 500 287
imp 501 86
all 502
imp 503 86
= 200 240
imp 505 86
all 506
imp 507 86
+ 240 1
= 509 5
imp 510 86
all 511
imp 512 86
* 287 5
= 429 514
imp 515 86
all 516
imp 517 86
imp 513 518
imp 508 519
imp 504 520
s 309
+ 522 1
= 523 371
imp 524 86
all 525
imp 526 86
* 309 17
s 528
+ 529 1
* 371 5
= 530 531
imp 532 86
all 533
imp 534 86
imp 105 535
imp 204 536
imp 527 537
all 538
s 391
+ 540 1
= 541 109
imp 542 86
all 543
imp 544 86
* 391 17
s 546
+ 547 1
= 548 145
imp 549 86
all 550
imp 551 86
imp 105 552
imp 204 553
imp 545 554
all 555
all 556
spec 216 235 257
spec 557 19 558
spec 539 249 559
spec 521 249 560
mp 498 561 257
= 200 124
imp 563 86
all 564
imp 565 86
= 200 232
imp 567 86
all 568
imp 569 86
= 200 230
imp 571 86
all 572
imp 573 86
* 230 5
= 200 575
imp 576 86
all 577
imp 578 86
imp 221 579
imp 574 580
spec 228 124 257
spec 581 109 582
= 0 124
imp 584 86
= 2 232
imp 586 86
all 587
imp 588 86
= 0 1
imp 590 86
imp 591 221
imp 94 592
spec 180 0 257
spec 593 124 594
spec 94 124 257
mp 589 595 596
= 124 0
refl 0
law 599
subst 162 0 124 257 600
mp 598 257 601
intro 602
mp 585 597 603
mp 570 583 604
= 0 109
imp 606 86
= 2 124
imp 608 86
all 609
imp 610 86
spec 593 109 594
spec 94 109 257
mp 611 612 613
= 109 0
subst 162 0 109 257 600
mp 615 257 616
intro 617
mp 607 614 618
mp 566 605 619
mp 492 562 620
spec 89 249 257
mp 488 621 622
mp 427 483 623
s 237
+ 625 1
= 626 262
imp 627 86
all 628
imp 629 86
= 417 625
imp 631 86
all 632
imp 633 86
s 279
= 434 635
imp 636 86
all 637
imp 638 86
+ 635 1
= 640 5
imp 641 86
all 642
imp 643 86
imp 644 438
imp 639 645
+ 312 1
= 647 17
imp 648 86
all 649
imp 650 86
= 647 5
imp 652 86
all 653
imp 654 86
imp 105 655
imp 651 656
all 657
s 252
spec 122 252 257
spec 658 659 660
spec 646 331 661
spec 99 252 257
mp 634 662 663
+ 236 1
= 665 236
imp 666 86
all 667
imp 668 86
= 200 236
imp 670 86
all 671
imp 672 86
s 235
+ 674 1
= 675 260
imp 676 86
all 677
imp 678 86
= 494 287
imp 680 86
all 681
imp 682 86
= 200 278
imp 684 86
all 685
imp 686 86
+ 278 1
= 688 5
imp 689 86
all 690
imp 691 86
= 640 514
imp 693 86
all 694
imp 695 86
imp 692 696
imp 687 697
imp 683 698
= 500 371
imp 700 86
all 701
imp 702 86
* 276 17
s 704
+ 705 1
= 706 531
imp 707 86
all 708
imp 709 86
imp 105 710
imp 204 711
imp 703 712
all 713
= 523 109
imp 715 86
all 716
imp 717 86
= 530 145
imp 719 86
all 720
imp 721 86
imp 105 722
imp 204 723
imp 718 724
all 725
all 726
spec 216 239 257
spec 727 19 728
spec 714 251 729
spec 699 251 730
mp 679 731 257
* 232 5
= 200 733
imp 734 86
all 735
imp 736 86
imp 221 737
imp 570 738
spec 228 109 257
spec 739 232 740
mp 566 741 619
= 0 232
imp 743 86
= 2 230
imp 745 86
all 746
imp 747 86
spec 593 232 594
spec 94 232 257
mp 748 749 750
= 232 0
subst 162 0 232 257 600
mp 752 257 753
intro 754
mp 744 751 755
mp 574 742 756
mp 673 732 757
spec 89 251 257
mp 669 758 759
mp 630 664 760
mp 421 624 761
mp 349 416 762
s 241
+ 764 1
= 765 264
imp 766 86
all 767
imp 768 86
= 339 764
imp 770 86
all 771
imp 772 86
s 282
= 356 774
imp 775 86
all 776
imp 777 86
+ 774 1
= 779 5
imp 780 86
all 781
imp 782 86
imp 783 360
imp 778 784
+ 315 1
= 786 17
imp 787 86
all 788
imp 789 86
= 786 5
imp 791 86
all 792
imp 793 86
imp 105 794
imp 790 795
all 796
s 255
spec 122 255 257
spec 797 798 799
spec 785 333 800
spec 99 255 257
mp 773 801 802
= 509 240
imp 804 86
all 805
imp 806 86
s 239
+ 808 1
= 809 260
imp 810 86
all 811
imp 812 86
= 675 287
imp 814 86
all 815
imp 816 86
= 200 281
imp 818 86
all 819
imp 820 86
+ 281 1
= 822 5
imp 823 86
all 824
imp 825 86
= 779 514
imp 827 86
all 828
imp 829 86
imp 826 830
imp 821 831
imp 817 832
= 494 371
imp 834 86
all 835
imp 836 86
* 231 17
s 838
+ 839 1
= 840 531
imp 841 86
all 842
imp 843 86
imp 105 844
imp 204 845
imp 837 846
all 847
= 500 109
imp 849 86
all 850
imp 851 86
= 706 145
imp 853 86
all 854
imp 855 86
imp 105 856
imp 204 857
imp 852 858
all 859
all 860
spec 216 254 257
spec 861 19 862
spec 848 233 863
spec 833 233 864
mp 813 865 257
= 200 275
imp 867 86
all 868
imp 869 86
* 275 5
= 200 871
imp 872 86
all 873
imp 874 86
imp 221 875
imp 870 876
spec 228 232 257
spec 877 124 878
mp 574 879 756
mp 570 880 604
mp 508 866 881
spec 89 233 257
mp 807 882 883
mp 769 803 884
mp 343 763 885
mp 274 338 886
+ 233 236
+ 888 240
* 889 260
+ 890 1
= 891 242
imp 892 86
all 893
imp 894 86
= 266 890
imp 896 86
all 897
imp 898 86
+ 240 278
+ 900 281
* 901 287
= 297 902
imp 903 86
all 904
imp 905 86
+ 902 1
= 907 5
imp 908 86
all 909
imp 910 86
imp 911 301
imp 906 912
* 371 314
+ 374 914
+ 915 1
= 916 17
imp 917 86
all 918
imp 919 86
= 916 5
imp 921 86
all 922
imp 923 86
imp 105 924
imp 920 925
all 926
+ 249 251
+ 928 233
* 929 19
spec 122 334 257
spec 927 930 931
spec 913 256 932
= 334 930
= 265 1
imp 935 301
spec 107 334 257
spec 936 930 937
* 109 124
* 1 939
* 1 251
* 124 232
* 1 942
* 5 939
* 5 251
* 5 942
* 17 939
* 17 251
* 17 942
+ 948 949
+ 947 950
+ 946 951
+ 945 952
+ 944 953
+ 943 954
+ 941 955
+ 940 956
= 1 890
= 890 1
+ 251 942
+ 939 960
+ 5 17
+ 1 962
* 961 963
* 232 230
+ 236 965
+ 942 966
+ 17 109
+ 5 968
* 967 969
= 970 1
+ 944 947
+ 940 972
+ 946 950
+ 945 974
+ 943 975
+ 941 976
+ 973 977
* 109 942
+ 949 979
+ 946 980
* 5 236
* 5 965
* 17 236
* 17 965
* 109 236
* 109 965
+ 986 987
+ 985 988
+ 984 989
+ 983 990
+ 982 991
+ 981 992
= 993 1
+ 972 977
+ 940 995
+ 980 992
+ 946 997
+ 946 1
= 998 999
= 997 1
+ 943 953
+ 941 1002
+ 944 1003
+ 979 988
+ 985 1005
+ 984 1006
+ 983 1007
+ 982 1008
+ 949 1009
= 1010 1
+ 944 1002
+ 941 1012
+ 949 1008
+ 982 1014
+ 982 1
= 1015 1016
+ 983 1
+ 949 1018
+ 949 1
+ 983 1020
= 1019 1021
+ 987 8
+ 987 1
+ 5 1024
= 1023 1025
all 1026
spec 34 944 257
spec 1027 943 1028
spec 1022 953 1029
refl 1013
law 1031
subst 1017 1012 955 1030 1032
+ 949 1016
+ 982 1020
= 1034 1035
spec 1027 941 1028
spec 1036 1002 1037
subst 1011 1013 956 1033 1038
+ 947 977
+ 944 1040
+ 979 992
+ 949 1042
= 1043 1020
= 1042 1
+ 947 976
+ 941 1046
+ 979 991
+ 982 1048
= 1049 1016
= 1048 1
+ 947 975
+ 943 1052
+ 979 990
+ 983 1054
= 1055 1018
= 1054 1
+ 947 974
+ 945 1058
+ 979 989
+ 984 1060
+ 984 1
= 1061 1062
+ 985 1
+ 979 1064
+ 979 1
+ 985 1066
= 1065 1067
* 124 965
+ 1069 8
+ 1069 1
+ 5 1071
= 1070 1072
all 1073
spec 34 947 257
spec 1074 946 1075
spec 1068 950 1076
refl 1059
law 1078
subst 1063 1058 952 1077 1079
+ 979 1062
+ 984 1066
= 1081 1082
spec 1074 945 1075
spec 1083 974 1084
subst 1057 1059 953 1080 1085
refl 1053
law 1087
subst 1056 1052 953 1086 1088
+ 979 1018
+ 983 1066
= 1090 1091
spec 1074 943 1075
spec 1092 975 1093
subst 1051 1053 1002 1089 1094
refl 1047
law 1096
subst 1050 1046 1002 1095 1097
+ 979 1016
+ 982 1066
= 1099 1100
spec 1074 941 1075
spec 1101 976 1102
subst 1045 1047 1003 1098 1103
refl 1041
law 1105
subst 1044 1040 1003 1104 1106
+ 980 1
+ 949 1066
= 1108 1109
+ 987 5
+ 1111 1
= 1112 1023
all 1113
spec 23 944 257
spec 1114 947 1115
spec 1110 977 1116
subst 1001 1041 1004 1107 1117
subst 1001 1004 956 1039 1118
refl 996
law 1120
subst 1000 995 956 1119 1121
+ 981 1
+ 946 1108
= 1123 1124
+ 985 5
+ 1126 1
+ 985 8
= 1127 1128
all 1129
spec 23 940 257
spec 1130 972 1131
spec 1125 977 1132
subst 994 996 957 1122 1133
* 939 963
* 960 963
+ 1135 1136
* 942 969
* 966 969
+ 1138 1139
= 1140 1
+ 973 1136
+ 981 1139
= 1143 1123
= 1139 1
+ 945 948
+ 941 1146
+ 946 949
+ 943 1148
+ 1147 1149
+ 984 986
+ 982 1151
+ 985 987
+ 983 1153
+ 1152 1154
= 1155 1
+ 1146 1149
+ 941 1157
+ 1151 1154
+ 982 1159
= 1160 1016
= 1159 1
+ 943 974
+ 945 1163
+ 984 1018
+ 983 1062
= 1165 1166
* 109 278
+ 1168 8
+ 1168 1
+ 5 1170
= 1169 1171
all 1172
spec 34 945 257
spec 1173 943 1174
spec 1167 974 1175
+ 948 1149
+ 945 1177
+ 986 1154
+ 984 1179
= 1180 1062
= 1179 1
+ 948 1148
+ 943 1183
+ 986 1153
+ 983 1185
= 1186 1018
+ 986 1064
+ 986 1
+ 985 1189
= 1188 1190
* 124 278
+ 1192 8
+ 1192 1
+ 5 1194
= 1193 1195
all 1196
spec 34 948 257
spec 1197 946 1198
spec 1191 949 1199
refl 1184
law 1201
subst 1187 1183 974 1200 1202
+ 986 1018
+ 983 1189
= 1204 1205
spec 1197 943 1198
spec 1206 1148 1207
subst 1182 1184 1163 1203 1208
refl 1178
law 1210
subst 1181 1177 1163 1209 1211
+ 1151 1
+ 984 1189
= 1213 1214
+ 1168 5
+ 1216 1
= 1217 1169
all 1218
spec 23 945 257
spec 1219 948 1220
spec 1215 1149 1221
subst 1162 1178 1164 1212 1222
subst 1162 1164 976 1176 1223
refl 1158
law 1225
subst 1161 1157 976 1224 1226
+ 1152 1
+ 982 1213
= 1228 1229
* 17 278
+ 1231 5
+ 1232 1
+ 1231 8
= 1233 1234
all 1235
spec 23 941 257
spec 1236 1146 1237
spec 1230 1149 1238
subst 1156 1158 977 1227 1239
* 251 963
* 942 963
+ 1241 1242
* 236 969
* 965 969
+ 1244 1245
= 1246 1
+ 1147 1242
+ 1152 1245
= 1249 1228
= 1245 1
* 942 1
* 942 962
+ 1252 1253
* 965 5
* 965 968
+ 1255 1256
= 1257 1
+ 943 1253
+ 983 1256
= 1260 1018
= 1256 1
* 942 5
* 942 17
+ 1263 1264
* 965 17
* 965 109
+ 1266 1267
= 1268 1
+ 946 1264
+ 985 1267
= 1271 1064
= 1267 1
* 17 232
* 124 1274
* 109 230
* 232 1276
= 1277 1
* 17 124
* 1279 232
* 251 1
* 232 1
* 109 1282
= 1281 1283
* 239 1
* 124 56
= 1285 1286
all 1287
spec 83 17 257
spec 1288 124 1289
spec 1284 232 1290
* 143 232
* 232 109
* 1293 230
* 1 230
= 1294 1295
* 1 232
= 1282 1297
spec 63 124 257
spec 1298 17 1299
refl 1292
law 1301
subst 1296 143 1279 1300 1302
= 1 1294
* 1293 1
* 232 254
= 1305 1306
* 575 1
* 230 56
= 1308 1309
all 1310
spec 83 124 257
spec 1311 17 1312
spec 1307 232 1313
subst 1304 1292 1275 1314 1302
subst 1278 1292 1280 1303 1315
subst 1278 1280 949 1291 1316
* 124 235
* 232 231
= 1319 1282
* 230 1
= 1321 1295
spec 63 232 257
spec 1322 17 1323
refl 1318
law 1325
subst 1320 235 1274 1324 1326
* 965 1
* 232 1321
= 1328 1329
spec 1311 232 1312
spec 1330 17 1331
subst 1273 1318 1275 1327 1332
subst 1273 1275 949 1317 1333
refl 1270
law 1335
subst 1272 1264 949 1334 1336
+ 1 1267
= 1268 1338
= 1266 1
* 5 232
* 124 1341
* 17 230
* 232 1343
= 1344 1
* 5 124
* 1346 232
* 1274 1
* 17 1282
= 1348 1349
* 145 1
* 109 56
= 1351 1352
all 1353
spec 83 5 257
spec 1354 124 1355
spec 1350 232 1356
* 239 232
* 235 230
= 1359 1295
spec 1298 5 1299
refl 1358
law 1362
subst 1360 239 1346 1361 1363
= 1 1359
* 235 1
* 232 67
= 1366 1367
spec 1311 5 1312
spec 1368 232 1369
subst 1365 1358 1342 1370 1363
subst 1345 1358 1347 1364 1371
subst 1345 1347 946 1357 1372
* 124 733
* 230 17
* 232 1375
= 1376 1282
spec 1322 5 1323
refl 1374
law 1379
subst 1377 733 1341 1378 1380
spec 1330 5 1331
subst 1340 1374 1342 1381 1382
subst 1340 1342 946 1373 1383
refl 1265
law 1385
subst 1339 1263 946 1384 1386
subst 1269 1270 1148 1337 1387
* 965 25
+ 1266 1328
= 1389 1390
* 230 275
* 1392 8
* 1392 5
* 1392 1
+ 1394 1395
= 1393 1396
all 1397
spec 71 942 257
spec 1398 5 1399
spec 1391 17 1400
subst 1262 1265 1148 1388 1401
refl 1259
law 1403
subst 1261 1253 1148 1402 1404
+ 1 1256
= 1257 1406
= 1255 1
* 124 1297
* 5 230
* 232 1410
= 1411 1
* 1 124
* 1413 232
* 1341 1
* 5 1282
= 1415 1416
spec 83 1 257
spec 82 124 1418
spec 1417 232 1419
* 124 1
* 1421 232
* 733 230
= 1423 1295
spec 1298 1 1299
refl 1422
law 1426
subst 1424 1421 1413 1425 1427
= 1 1423
* 733 1
* 232 56
= 1430 1431
spec 1311 1 1312
spec 1432 232 1433
subst 1429 1422 1409 1434 1427
subst 1412 1422 1414 1428 1435
subst 1412 1414 943 1420 1436
* 124 1282
* 232 575
= 1439 1282
spec 1322 1 1323
refl 1438
law 1442
subst 1440 1282 1297 1441 1443
spec 1330 1 1331
subst 1408 1438 1409 1444 1445
subst 1408 1409 943 1437 1446
refl 1254
law 1448
subst 1407 1252 943 1447 1449
subst 1258 1259 1149 1405 1450
* 965 8
+ 1255 1328
= 1452 1453
spec 1398 1 1399
spec 1454 962 1455
subst 1251 1254 1149 1451 1456
refl 1248
law 1458
subst 1250 1242 1149 1457 1459
+ 1 1245
= 1246 1461
= 1244 1
* 251 962
+ 1281 1464
* 236 5
* 236 968
+ 1466 1467
= 1468 1
+ 941 1464
+ 982 1467
= 1471 1016
= 1467 1
* 251 5
* 251 17
+ 1474 1475
* 236 17
* 236 109
+ 1477 1478
= 1479 1
+ 945 1475
+ 984 1478
= 1482 1062
= 1478 1
* 109 1274
* 124 1276
= 1486 1
* 17 109
* 1488 232
* 939 1
* 109 1421
= 1490 1491
spec 1288 109 1289
spec 1492 232 1493
* 109 17
* 1495 232
* 249 230
= 1497 1295
= 1421 1413
spec 63 109 257
spec 1499 17 1500
refl 1496
law 1502
subst 1498 1495 1488 1501 1503
= 1 1497
* 249 1
* 124 254
= 1506 1507
all 1432
spec 83 109 257
spec 1509 17 1510
spec 1508 232 1511
subst 1505 1496 1485 1512 1503
subst 1487 1496 1489 1504 1513
subst 1487 1489 948 1494 1514
* 109 235
* 124 231
= 1517 1421
refl 1516
law 1519
subst 1518 235 1274 1324 1520
* 236 1
* 124 1321
= 1522 1523
spec 1509 232 1510
spec 1524 17 1525
subst 1484 1516 1485 1521 1526
subst 1484 1485 948 1515 1527
refl 1481
law 1529
subst 1483 1475 948 1528 1530
+ 1 1478
= 1479 1532
= 1477 1
* 109 1341
* 124 1343
= 1536 1
* 5 109
* 1538 232
* 1279 1
* 17 1421
= 1540 1541
spec 1354 109 1355
spec 1542 232 1543
* 145 232
* 143 230
= 1546 1295
spec 1499 5 1500
refl 1545
law 1549
subst 1547 145 1538 1548 1550
= 1 1546
* 143 1
* 124 67
= 1553 1554
spec 1509 5 1510
spec 1555 232 1556
subst 1552 1545 1535 1557 1550
subst 1537 1545 1539 1551 1558
subst 1537 1539 945 1544 1559
* 109 733
* 124 1375
= 1562 1421
refl 1561
law 1564
subst 1563 733 1341 1378 1565
spec 1524 5 1525
subst 1534 1561 1535 1566 1567
subst 1534 1535 945 1560 1568
refl 1476
law 1570
subst 1533 1474 945 1569 1571
subst 1480 1481 1146 1531 1572
* 236 25
+ 1477 1522
= 1574 1575
* 278 8
* 278 5
* 278 1
+ 1578 1579
= 1577 1580
all 1581
spec 71 251 257
spec 1582 5 1583
spec 1576 17 1584
subst 1473 1476 1146 1573 1585
refl 1470
law 1587
subst 1472 1464 1146 1586 1588
+ 1 1467
= 1468 1590
= 1466 1
* 109 1297
* 124 1410
= 1594 1
* 1 109
* 1596 232
* 1346 1
* 5 1421
= 1598 1599
spec 82 109 1418
spec 1600 232 1601
* 254 232
* 239 230
= 1604 1295
spec 1499 1 1500
refl 1603
law 1607
subst 1605 254 1596 1606 1608
= 1 1604
spec 1509 1 1510
spec 1287 232 1611
subst 1610 1603 1593 1612 1608
subst 1595 1603 1597 1609 1613
subst 1595 1597 941 1602 1614
* 124 575
= 1616 1421
refl 1283
law 1618
subst 1617 1282 1297 1441 1619
spec 1524 1 1525
subst 1592 1283 1593 1620 1621
subst 1592 1593 941 1615 1622
refl 1465
law 1624
subst 1591 1281 941 1623 1625
subst 1469 1470 1147 1589 1626
* 236 8
+ 1466 1522
= 1628 1629
spec 1582 1 1583
spec 1630 962 1631
subst 1463 1465 1147 1627 1632
refl 1243
law 1634
subst 1462 1241 1147 1633 1635
subst 1247 1248 1150 1460 1636
* 966 1
+ 1522 1328
= 1638 1639
+ 278 5
* 1641 1
+ 1579 56
= 1642 1643
all 1644
spec 77 251 257
spec 1645 942 1646
spec 1640 963 1647
subst 1145 1243 1150 1637 1648
subst 1145 1150 977 1240 1649
refl 1142
law 1651
subst 1144 1136 977 1650 1652
+ 1 1139
= 1140 1654
= 1138 1
* 939 962
+ 1490 1657
* 942 968
+ 1263 1659
= 1660 1
+ 940 1657
+ 946 1659
= 1663 999
= 1659 1
* 939 5
* 939 17
+ 1666 1667
* 942 109
+ 1264 1669
= 1670 1
+ 944 1667
+ 949 1669
= 1673 1020
= 1669 1
* 109 1279
* 124 251
= 1677 1
* 1488 124
spec 1492 124 1493
* 1495 124
* 249 232
= 1682 1297
refl 1681
law 1684
subst 1683 1495 1488 1501 1685
= 1 1682
spec 1508 124 1511
subst 1687 1681 1676 1688 1685
subst 1678 1681 1679 1686 1689
subst 1678 1679 947 1680 1690
* 109 143
* 124 1293
= 1693 1421
refl 1692
law 1695
subst 1694 143 1279 1300 1696
= 1252 1438
spec 1509 124 1510
spec 1698 17 1699
subst 1675 1692 1676 1697 1700
subst 1675 1676 947 1691 1701
refl 1672
law 1703
subst 1674 1667 947 1702 1704
+ 1 1669
= 1670 1706
= 1264 1
* 109 1346
= 1275 1
* 1538 124
spec 1542 124 1543
* 145 124
= 1292 1297
refl 1713
law 1715
subst 1714 145 1538 1548 1716
= 1 1292
spec 1555 124 1556
subst 1718 1713 1709 1719 1716
subst 1710 1713 1711 1717 1720
subst 1710 1711 944 1712 1721
* 109 239
= 1318 1421
refl 1723
law 1725
subst 1724 239 1346 1361 1726
spec 1698 5 1699
subst 1708 1723 1709 1727 1728
subst 1708 1709 944 1722 1729
refl 1668
law 1731
subst 1707 1666 944 1730 1732
subst 1671 1672 972 1705 1733
* 942 25
+ 1264 1252
= 1735 1736
all 1454
spec 71 939 257
spec 1738 5 1739
spec 1737 17 1740
subst 1665 1668 972 1734 1741
refl 1662
law 1743
subst 1664 1657 972 1742 1744
+ 1 1659
= 1660 1746
= 1263 1
* 109 1413
= 1342 1
* 1596 124
spec 1600 124 1601
* 254 124
= 1358 1297
refl 1753
law 1755
subst 1754 254 1596 1606 1756
= 1 1358
spec 1287 124 1611
subst 1758 1753 1749 1759 1756
subst 1750 1753 1751 1757 1760
subst 1750 1751 940 1752 1761
= 1374 1421
refl 1491
law 1764
subst 1763 1421 1413 1425 1765
spec 1698 1 1699
subst 1748 1491 1749 1766 1767
subst 1748 1749 940 1762 1768
refl 1658
law 1770
subst 1747 1490 940 1769 1771
subst 1661 1662 973 1745 1772
* 942 8
+ 1263 1252
= 1774 1775
spec 1738 1 1739
spec 1776 962 1777
subst 1656 1658 973 1773 1778
refl 1137
law 1780
subst 1655 1135 973 1779 1781
subst 1141 1142 978 1653 1782
* 967 1
+ 1252 1638
= 1784 1785
+ 965 5
* 1787 1
+ 1328 56
= 1788 1789
all 1790
spec 77 939 257
spec 1791 960 1792
spec 1786 963 1793
subst 971 1137 978 1783 1794
subst 971 978 957 1134 1795
* 961 19
* 967 260
= 1798 1784
= 260 1
+ 962 1
+ 968 5
= 1802 1
+ 5 42
+ 109 8
+ 5 110
= 1805 1806
all 1807
spec 34 5 257
spec 1808 1 1809
spec 32 17 1810
+ 17 132
= 1812 25
+ 1 109
= 110 1814
spec 15 17 257
spec 1815 1 1816
refl 31
law 1818
subst 1813 25 42 1817 1819
+ 968 1
+ 17 110
= 1821 1822
+ 132 1
= 1824 1805
all 1825
spec 23 5 257
spec 1826 17 1827
spec 1823 1 1828
subst 1803 31 1804 1820 1829
subst 1803 1804 963 1811 1830
= 260 13
spec 1815 5 1816
refl 19
law 1834
subst 1832 18 962 1833 1835
subst 1800 1801 963 1831 1836
refl 1797
law 1838
subst 1799 19 963 1837 1839
* 1 260
= 890 1841
= 889 1
+ 939 251
+ 1844 942
+ 942 236
+ 1846 1
+ 942 665
= 1847 1848
+ 1787 1
+ 965 8
= 1850 1851
all 1852
spec 23 939 257
spec 1853 251 1854
spec 1849 942 1855
+ 1844 233
+ 1846 240
= 1858 1847
spec 1322 124 1323
refl 1857
law 1861
subst 1859 233 942 1860 1862
+ 1 240
= 889 1864
+ 1 236
= 888 1866
spec 1298 109 1299
refl 928
law 1869
subst 1867 249 939 1868 1870
refl 929
law 1872
subst 1865 928 1844 1871 1873
subst 1843 1857 1845 1863 1874
subst 1843 1845 961 1856 1875
refl 930
law 1877
subst 1842 929 961 1876 1878
subst 959 1797 964 1840 1879
subst 959 964 957 1796 1880
subst 958 930 957 1881 1878
+ 947 948
+ 945 1883
+ 944 1884
+ 941 1885
+ 940 1886
+ 1887 1149
+ 979 986
+ 984 1889
+ 949 1890
+ 982 1891
+ 946 1892
+ 1893 1154
= 1894 1
+ 1886 1149
+ 940 1896
+ 1892 1154
+ 946 1898
= 1899 999
= 1898 1
+ 1885 1149
+ 941 1902
+ 1891 1154
+ 982 1904
= 1905 1016
= 1904 1
+ 1884 1149
+ 944 1908
+ 1890 1154
+ 949 1910
= 1911 1020
= 1910 1
+ 943 952
+ 945 1914
spec 1167 952 1175
+ 1883 1149
+ 945 1917
+ 1889 1154
+ 984 1919
= 1920 1062
= 1919 1
+ 947 1163
+ 983 989
+ 979 1924
= 1925 1
+ 943 1058
+ 983 1060
= 1928 1018
refl 1927
law 1930
subst 1929 1058 952 1077 1931
spec 1092 974 1093
subst 1926 1927 1914 1932 1933
+ 947 1177
+ 979 1179
= 1936 1066
refl 1935
law 1938
subst 1937 1177 1163 1209 1939
+ 1889 1
+ 979 1189
= 1941 1942
+ 1069 5
+ 1944 1
= 1945 1070
all 1946
spec 23 947 257
spec 1947 948 1948
spec 1943 1149 1949
subst 1922 1935 1923 1940 1950
subst 1922 1923 1914 1934 1951
refl 1918
law 1953
subst 1921 1917 1914 1952 1954
+ 1890 1
+ 984 1941
= 1956 1957
spec 1219 1883 1220
spec 1958 1149 1959
subst 1913 1918 1915 1955 1960
subst 1913 1915 1002 1916 1961
refl 1909
law 1963
subst 1912 1908 1002 1962 1964
+ 1891 1
+ 949 1956
= 1966 1967
spec 1114 1884 1115
spec 1968 1149 1969
subst 1907 1909 1012 1965 1970
subst 1907 1012 955 1030 1971
refl 1903
law 1973
subst 1906 1902 955 1972 1974
+ 1892 1
+ 982 1966
= 1976 1977
spec 1236 1885 1237
spec 1978 1149 1979
subst 1901 1903 956 1975 1980
refl 1897
law 1982
subst 1900 1896 956 1981 1983
+ 1893 1
+ 946 1976
= 1985 1986
spec 1130 1886 1131
spec 1987 1149 1988
subst 1895 1897 957 1984 1989
+ 1887 333
+ 1893 264
= 1992 1985
= 264 1
* 963 942
* 969 965
= 1996 1
* 962 942
+ 943 1998
* 968 965
+ 983 2000
= 2001 1018
* 968 1
+ 67 254
= 2003 2004
* 132 1
+ 254 56
= 2006 2007
all 2008
spec 77 5 257
spec 2009 17 2010
spec 2005 942 2011
refl 1999
law 2013
subst 2002 1998 1148 2012 2014
* 969 1
+ 56 2003
= 2016 2017
spec 77 1 257
spec 76 962 2019
spec 2018 942 2020
subst 1997 1999 1149 2015 2021
* 963 233
* 969 240
= 2024 2016
refl 2023
law 2026
subst 2025 233 942 1860 2027
* 1 240
= 264 2029
refl 333
law 2031
subst 2030 19 963 1837 2032
subst 1994 2023 1995 2028 2033
subst 1994 1995 1149 2022 2034
refl 1991
law 2036
subst 1993 333 1149 2035 2037
+ 1 264
= 265 2039
= 263 1
+ 973 1147
+ 981 1152
= 2043 1
+ 972 1147
+ 940 2045
+ 980 1152
+ 946 2047
= 2048 999
= 2047 1
+ 941 1884
+ 944 2051
spec 1036 1884 1037
+ 947 1147
+ 944 2054
+ 979 1152
+ 949 2056
= 2057 1020
= 2056 1
+ 947 1146
+ 941 2060
+ 979 1151
+ 982 2062
= 2063 1016
spec 1083 948 1084
refl 2061
law 2066
subst 2064 2060 1884 2065 2067
spec 1101 1146 1102
subst 2059 2061 2051 2068 2069
refl 2055
law 2071
subst 2058 2054 2051 2070 2072
spec 1110 1147 1116
subst 2050 2055 2052 2073 2074
subst 2050 2052 1886 2053 2075
refl 2046
law 2077
subst 2049 2045 1886 2076 2078
spec 1125 1147 1132
subst 2044 2046 1887 2079 2080
+ 973 331
+ 981 262
= 2083 1123
= 262 1
* 963 251
* 969 236
= 2087 1
* 962 251
+ 941 2089
* 968 236
+ 982 2091
= 2092 1016
spec 2005 251 2011
refl 2090
law 2095
subst 2093 2089 1146 2094 2096
spec 2018 251 2020
subst 2088 2090 1147 2097 2098
* 1 236
= 262 2100
refl 331
law 2102
subst 2101 19 963 1837 2103
subst 2085 2086 1147 2099 2104
refl 2082
law 2106
subst 2084 331 1147 2105 2107
+ 1 262
= 263 2109
= 261 1
* 963 939
* 969 942
= 2113 1
* 962 939
+ 940 2115
* 968 942
+ 946 2117
= 2118 999
spec 2005 939 2011
refl 2116
law 2121
subst 2119 2115 972 2120 2122
spec 2018 939 2020
subst 2114 2116 973 2123 2124
* 963 249
* 969 233
= 2127 2016
refl 2126
law 2129
subst 2128 249 939 1868 2130
* 1 233
= 261 2132
refl 330
law 2134
subst 2133 19 963 1837 2135
subst 2111 2126 2112 2131 2136
subst 2111 2112 973 2125 2137
refl 332
law 2139
subst 2110 330 973 2138 2140
subst 2041 2082 2042 2108 2141
subst 2041 2042 1887 2081 2142
refl 334
law 2144
subst 2040 332 1887 2143 2145
subst 935 1991 1888 2038 2146
subst 935 1888 957 1990 2147
subst 935 957 930 1882 2148
mp 934 938 2149
mp 899 933 2150
* 240 124
* 2152 260
+ 2153 1
= 2154 242
imp 2155 86
all 2156
imp 2157 86
= 891 2153
imp 2159 86
all 2160
imp 2161 86
* 281 232
* 2163 287
= 907 2164
imp 2165 86
all 2166
imp 2167 86
+ 2164 1
= 2169 5
imp 2170 86
all 2171
imp 2172 86
imp 2173 911
imp 2168 2174
+ 281 311
+ 2176 314
* 2177 371
+ 2178 1
= 2179 17
imp 2180 86
all 2181
imp 2182 86
= 2179 5
imp 2184 86
all 2185
imp 2186 86
imp 105 2187
imp 2183 2188
all 2189
* 233 109
* 2191 19
spec 122 930 257
spec 2190 2192 2193
spec 2175 256 2194
+ 260 1
= 2196 260
imp 2197 86
all 2198
imp 2199 86
+ 889 1
= 2201 2152
imp 2202 86
all 2203
imp 2204 86
+ 901 1
= 2206 2163
imp 2207 86
all 2208
imp 2209 86
+ 287 1
= 2211 5
imp 2212 86
all 2213
imp 2214 86
* 2163 5
= 907 2216
imp 2217 86
all 2218
imp 2219 86
imp 2215 2220
imp 2210 2221
+ 2177 1
* 314 230
= 2223 2224
imp 2225 86
all 2226
imp 2227 86
* 2177 17
+ 2229 1
* 2224 5
= 2230 2231
imp 2232 86
all 2233
imp 2234 86
imp 105 2235
imp 2228 2236
all 2237
+ 314 393
* 390 308
+ 2239 2240
+ 2241 1
= 2242 109
imp 2243 86
all 2244
imp 2245 86
* 2241 17
+ 2247 1
= 2248 145
imp 2249 86
all 2250
imp 2251 86
imp 105 2252
imp 2246 2253
all 2254
all 2255
spec 154 929 257
spec 2256 2191 2257
spec 2238 19 2258
spec 2222 19 2259
mp 2205 2260 257
spec 89 19 257
mp 2200 2261 2262
mp 2162 2195 2263
= 2192 256
= 2153 1
imp 2266 2173
spec 107 2192 257
spec 2267 256 2268
* 1 979
* 5 979
* 17 979
+ 2271 2272
+ 2270 2273
= 1 242
= 242 1
+ 2273 2270
* 17 1069
* 109 1069
+ 2278 2279
* 5 1069
+ 2280 2281
= 2282 1
+ 2270 2272
+ 2271 2284
+ 2281 1
+ 2278 2286
+ 2278 1
+ 2281 2288
= 2287 2289
* 232 1392
* 109 2291
+ 2292 8
+ 2292 1
+ 5 2294
= 2293 2295
all 2296
spec 34 2271 257
spec 2297 2270 2298
spec 2290 2272 2299
+ 2272 2270
+ 2271 2301
+ 2279 2281
+ 2278 2303
= 2304 2288
+ 2279 1
+ 1 2279
= 2306 2307
spec 15 2272 257
spec 2308 2270 2309
refl 2302
law 2311
subst 2305 2301 2284 2310 2312
+ 2280 1
+ 2278 2306
= 2314 2315
+ 2292 5
+ 2317 1
= 2318 2293
all 2319
spec 23 2271 257
spec 2320 2272 2321
spec 2316 2270 2322
subst 2283 2302 2285 2313 2323
subst 2283 2285 2274 2300 2324
+ 2273 255
+ 2280 241
= 2327 2314
= 241 1
* 1596 942
spec 1600 942 1601
* 1596 233
* 1346 240
= 2333 1598
refl 2332
law 2335
subst 2334 233 942 1860 2336
= 241 2029
refl 255
law 2339
subst 2338 254 1596 1606 2340
subst 2329 2332 2330 2337 2341
subst 2329 2330 2270 2331 2342
refl 2326
law 2344
subst 2328 255 2270 2343 2345
+ 1 241
= 242 2347
= 238 1
+ 2272 2271
spec 2308 2271 2309
+ 2272 252
+ 2279 237
= 2353 2306
= 237 1
* 1346 251
* 1274 236
= 2357 1
* 5 1677
* 232 236
* 17 2360
= 2361 67
= 2360 1
* 939 232
spec 1698 232 1699
* 233 230
= 2366 1295
refl 1682
law 2368
subst 2367 249 939 1868 2369
= 1 2366
* 233 1
* 232 1421
= 2372 2373
spec 1311 109 1312
spec 2374 232 2375
subst 2371 1682 1677 2376 2369
subst 2363 1682 2364 2370 2377
subst 2363 2364 979 2365 2378
refl 2359
law 2380
subst 2362 1677 979 2379 2381
spec 1350 251 1356
subst 2358 2359 2271 2382 2383
= 237 2100
refl 252
law 2386
subst 2385 239 1346 1361 2387
subst 2355 2356 2271 2384 2388
refl 2352
law 2390
subst 2354 252 2271 2389 2391
+ 1 237
= 238 2393
= 234 1
* 1274 939
* 1276 942
= 2397 1
* 232 939
* 17 2399
* 230 942
* 109 2401
= 2402 254
= 2401 1
* 109 233
* 124 240
= 2406 1421
refl 2405
law 2408
subst 2407 233 942 1860 2409
* 251 124
spec 1524 124 1525
* 1293 124
* 230 124
* 2414 232
= 2415 1297
spec 1322 109 1323
refl 2413
law 2418
subst 2416 1293 251 2417 2419
= 1 2415
* 2414 1
* 230 1421
= 2422 2423
* 871 1
* 275 56
= 2425 2426
all 2427
spec 83 232 257
spec 2428 109 2429
spec 2424 124 2430
subst 2421 2413 2399 2431 2419
subst 2404 2413 2411 2420 2432
subst 2404 2411 2405 2412 2433
subst 2404 2405 979 2410 2434
refl 2400
law 2436
subst 2403 2399 979 2435 2437
* 1276 1
* 109 1321
= 2439 2440
spec 1288 232 1289
spec 2441 939 2442
subst 2398 2400 2272 2438 2443
* 1274 249
* 1276 233
= 2446 2439
refl 2445
law 2448
subst 2447 249 939 1868 2449
= 234 2132
refl 250
law 2452
subst 2451 235 1274 1324 2453
subst 2395 2445 2396 2450 2454
subst 2395 2396 2272 2444 2455
refl 253
law 2457
subst 2394 250 2272 2456 2458
subst 2349 2352 2350 2392 2459
subst 2349 2350 2273 2351 2460
refl 256
law 2462
subst 2348 253 2273 2461 2463
subst 2276 2326 2277 2346 2464
subst 2276 2277 2274 2325 2465
subst 2275 256 2274 2466 2463
* 979 963
* 1069 969
= 2469 1
* 979 1
* 979 962
+ 2471 2472
* 1069 5
* 1069 968
+ 2474 2475
= 2476 1
+ 2270 2472
+ 2281 2475
= 2479 2286
= 2475 1
* 979 5
* 979 17
+ 2482 2483
* 1069 17
* 1069 109
+ 2485 2486
= 2487 1
+ 2271 2483
+ 2278 2486
= 2490 2288
= 2486 1
* 109 949
* 124 987
= 2494 1
* 1488 942
spec 1492 942 1493
* 1495 942
* 249 965
* 1 965
= 2499 2500
refl 2498
law 2502
subst 2501 1495 1488 1501 2503
= 1 2499
spec 1508 942 1511
subst 2505 2498 2493 2506 2503
subst 2495 2498 2496 2504 2507
subst 2495 2496 2272 2497 2508
* 109 1264
* 124 1267
= 2511 1421
refl 2510
law 2513
subst 2512 1264 949 1334 2514
* 1069 1
* 124 1328
= 2516 2517
spec 1509 942 1510
spec 2518 17 2519
subst 2492 2510 2493 2515 2520
subst 2492 2493 2272 2509 2521
refl 2489
law 2523
subst 2491 2483 2272 2522 2524
+ 1 2486
= 2487 2526
= 2485 1
* 109 946
* 124 985
= 2530 1
* 1538 942
spec 1542 942 1543
* 145 942
* 143 965
= 2535 2500
refl 2534
law 2537
subst 2536 145 1538 1548 2538
= 1 2535
spec 1555 942 1556
subst 2540 2534 2529 2541 2538
subst 2531 2534 2532 2539 2542
subst 2531 2532 2271 2533 2543
* 109 1263
* 124 1266
= 2546 1421
refl 2545
law 2548
subst 2547 1263 946 1384 2549
spec 2518 5 2519
subst 2528 2545 2529 2550 2551
subst 2528 2529 2271 2544 2552
refl 2484
law 2554
subst 2527 2482 2271 2553 2555
subst 2488 2489 2273 2525 2556
* 1069 25
+ 2485 2516
= 2558 2559
* 2291 8
* 2291 5
* 2291 1
+ 2562 2563
= 2561 2564
all 2565
spec 71 979 257
spec 2566 5 2567
spec 2560 17 2568
subst 2481 2484 2273 2557 2569
refl 2478
law 2571
subst 2480 2472 2273 2570 2572
+ 1 2475
= 2476 2574
= 2474 1
* 109 943
* 124 983
= 2578 1
* 254 942
* 239 965
= 2581 2500
refl 2580
law 2583
subst 2582 254 1596 1606 2584
= 1 2581
spec 1287 942 1611
subst 2586 2580 2577 2587 2584
subst 2579 2580 2330 2585 2588
subst 2579 2330 2270 2331 2589
* 109 1252
* 124 1255
= 2592 1421
refl 2591
law 2594
subst 2593 1252 943 1447 2595
spec 2518 1 2519
subst 2576 2591 2577 2596 2597
subst 2576 2577 2270 2590 2598
refl 2473
law 2600
subst 2575 2471 2270 2599 2601
subst 2477 2478 2274 2573 2602
* 1069 8
+ 2474 2516
= 2604 2605
spec 2566 1 2567
spec 2606 962 2607
subst 2470 2473 2274 2603 2608
* 979 19
* 1069 260
= 2611 2516
refl 2610
law 2613
subst 2612 19 963 1837 2614
= 2153 1841
= 2152 1
* 965 124
= 2618 1
* 232 2414
= 2620 1282
refl 1693
law 2622
subst 2621 1293 251 2417 2623
spec 1330 109 1331
subst 2619 1693 1677 2624 2625
subst 2619 1677 979 2379 2626
= 2152 1413
refl 2191
law 2629
subst 2628 233 942 1860 2630
subst 2617 1669 979 2627 2631
refl 2192
law 2633
subst 2616 2191 979 2632 2634
subst 2266 2610 2468 2615 2635
subst 2266 2468 2274 2609 2636
subst 2266 2274 256 2467 2637
mp 2265 2269 2638
mp 2158 2264 2639
mp 895 2151 2640
mp 270 887 2641
mp 248 258 2642
intro 2643
intro 2644
intro 2645
intro 2646
intro 2647
intro 2648
intro 2649
gen 2650
gen 2651
gen 2652
gen 2653
gen 2654
gen 2655
intro 2656
* 51 51
+ 2658 1
= 2659 66
imp 2660 86
all 2661
imp 2662 86
= 200 2658
imp 2664 86
all 2665
imp 2666 86
= 2659 5
imp 2668 86
all 2669
imp 2670 86
imp 2671 221
imp 2667 2672
imp 105 221
imp 204 2674
all 2675
spec 122 51 257
spec 2676 2658 2677
spec 2673 56 2678
= 51 2658
= 51 1
imp 2681 221
spec 107 51 257
spec 2682 2658 2683
= 1 2658
spec 53 51 257
refl 2658
law 2687
subst 2685 2658 51 2686 2688
mp 2680 2684 2689
mp 2667 2679 2690
= 200 109
imp 2692 86
all 2693
imp 2694 86
= 2659 145
imp 2696 86
all 2697
imp 2698 86
imp 221 2699
imp 2695 2700
* 51 17
+ 2702 1
= 2703 239
imp 2704 86
all 2705
imp 2706 86
imp 105 2707
imp 566 2708
all 2709
= 2703 145
imp 2711 86
all 2712
imp 2713 86
imp 105 2714
imp 2695 2715
all 2716
all 2717
spec 154 51 257
spec 2718 5 2719
spec 2710 51 2720
spec 2701 1 2721
mp 204 2722 257
mp 221 2723 257
mp 2663 2691 2724
intro 2725
intro 2726
gen 2727
gen 2728
mp 229 2657 2729
intro 2730
* 182 17
+ 2732 1
= 2733 145
imp 2734 86
all 2735
imp 2736 86
= 206 2732
imp 2738 86
all 2739
imp 2740 86
s 1293
+ 2742 1
s 232
* 2744 109
= 2743 2745
imp 2746 86
all 2747
imp 2748 86
+ 2745 1
= 2750 5
imp 2751 86
all 2752
imp 2753 86
= 2743 5
imp 2755 86
all 2756
imp 2757 86
imp 2754 2758
imp 2749 2759
s 2414
+ 2761 1
= 2762 17
imp 2763 86
all 2764
imp 2765 86
= 2762 5
imp 2767 86
all 2768
imp 2769 86
imp 105 2770
imp 2766 2771
all 2772
s 109
* 2774 5
s 145
spec 122 2776 257
spec 2773 2775 2777
spec 2760 67 2778
+ 143 51
+ 2780 1
= 2781 2732
imp 2782 86
all 2783
imp 2784 86
= 206 2780
imp 2786 86
all 2787
imp 2788 86
+ 1293 51
= 2743 2790
imp 2791 86
all 2792
imp 2793 86
+ 2790 1
= 2795 5
imp 2796 86
all 2797
imp 2798 86
imp 2799 2758
imp 2794 2800
+ 145 51
spec 2773 2802 2777
spec 2801 2775 2803
= 2776 2802
= 205 1
imp 2806 2758
spec 107 2776 257
spec 2807 2802 2808
+ 51 1538
= 1 2780
= 2780 1
+ 1538 51
+ 1279 1
+ 1 1279
= 2814 2815
spec 15 1538 257
spec 2816 51 2817
+ 1 51
= 2780 2819
refl 2802
law 2821
subst 2820 145 1538 1548 2822
subst 2812 2813 2810 2818 2823
subst 2811 2802 2810 2824 2822
s 1538
+ 1279 51
= 1 2827
= 2827 1
+ 1538 0
s 2830
+ 1279 0
s 2832
= 2833 164
add0 1538
law 2835
refl 2831
law 2837
subst 2834 2830 1538 2836 2838
addS 1538 0
law 2840
subst 2829 2831 2826 2839 2841
refl 2813
law 2843
subst 2828 2813 2826 2842 2844
= 205 164
refl 2776
law 2847
subst 2846 145 1538 1548 2848
subst 2806 2826 2813 2845 2849
subst 2806 2813 2810 2818 2850
subst 2806 2810 2802 2825 2851
mp 2805 2809 2852
mp 2789 2804 2853
+ 143 17
+ 2855 1
= 2856 2732
imp 2857 86
all 2858
imp 2859 86
= 2781 2855
imp 2861 86
all 2862
imp 2863 86
+ 1293 109
= 2795 2865
imp 2866 86
all 2867
imp 2868 86
+ 2865 1
= 2870 5
imp 2871 86
all 2872
imp 2873 86
imp 2874 2799
imp 2869 2875
+ 2414 51
+ 2877 1
= 2878 17
imp 2879 86
all 2880
imp 2881 86
= 2878 5
imp 2883 86
all 2884
imp 2885 86
imp 105 2886
imp 2882 2887
all 2888
+ 145 5
spec 122 2802 257
spec 2889 2890 2891
spec 2876 2775 2892
= 144 143
imp 2894 86
all 2895
imp 2896 86
+ 1293 1
= 2898 1293
imp 2899 86
all 2900
imp 2901 86
+ 1293 5
= 2795 2903
imp 2904 86
all 2905
imp 2906 86
imp 221 2907
imp 2902 2908
+ 2414 1
= 2910 2414
imp 2911 86
all 2912
imp 2913 86
+ 2414 17
+ 2915 1
+ 2414 5
= 2916 2917
imp 2918 86
all 2919
imp 2920 86
imp 105 2921
imp 2914 2922
all 2923
* 275 232
+ 2925 1
= 2926 109
imp 2927 86
all 2928
imp 2929 86
+ 2925 17
+ 2931 1
= 2932 132
imp 2933 86
all 2934
imp 2935 86
imp 105 2936
imp 2930 2937
all 2938
all 2939
spec 141 145 257
spec 2940 145 2941
spec 2924 51 2942
spec 2909 5 2943
spec 89 145 257
mp 2897 2944 2945
mp 204 2946 257
mp 2864 2893 2947
= 2890 2775
= 2855 1
imp 2950 2874
spec 107 2890 257
spec 2951 2775 2952
+ 5 1538
= 1 2732
= 2732 1
+ 51 109
* 2957 5
+ 51 124
* 2959 17
= 2960 1
* 51 5
+ 2962 145
+ 2702 143
= 2964 1
+ 5 145
+ 17 143
= 2967 25
refl 2966
law 2969
subst 2968 145 1538 1548 2970
+ 1 143
= 2964 2972
spec 53 5 257
refl 2963
law 2975
subst 2973 2962 5 2974 2976
subst 2965 2966 2954 2971 2977
* 2959 1
+ 52 1421
= 2979 2980
+ 51 5
* 2982 1
+ 52 56
= 2983 2984
all 2985
spec 77 51 257
spec 2986 109 2987
spec 2981 5 2988
subst 2961 2963 2954 2978 2989
* 1 17
= 2732 2991
= 182 1
+ 109 51
+ 1 124
= 125 2995
spec 15 109 257
spec 2996 51 2997
+ 124 51
= 1 2999
= 2999 1
+ 109 0
s 3002
+ 124 0
s 3004
= 3005 164
add0 109
law 3007
refl 3003
law 3009
subst 3006 3002 109 3008 3010
addS 109 0
law 3012
subst 3001 3003 2774 3011 3013
refl 2994
law 3015
subst 3000 2994 2774 3014 3016
subst 2993 2994 2957 2998 3017
refl 2775
law 3019
subst 2992 2774 2957 3018 3020
subst 2956 2958 2954 2990 3021
subst 2955 2775 2954 3022 3020
+ 1538 5
spec 2816 5 2817
= 2855 42
refl 2890
law 3027
subst 3026 145 1538 1548 3028
subst 2950 3024 2954 3025 3029
subst 2950 2954 2775 3023 3030
mp 2949 2953 3031
mp 2860 2948 3032
mp 2785 2854 3033
mp 2741 2779 3034
+ 2744 1
= 3036 124
imp 3037 86
all 3038
imp 3039 86
= 2750 239
imp 3041 86
all 3042
imp 3043 86
imp 118 3044
imp 3040 3045
s 230
+ 3047 1
= 3048 232
imp 3049 86
all 3050
imp 3051 86
* 3047 17
+ 3053 1
= 3054 733
imp 3055 86
all 3056
imp 3057 86
imp 105 3058
imp 3052 3059
all 3060
s 275
+ 3062 1
= 3063 109
imp 3064 86
all 3065
imp 3066 86
* 3062 17
+ 3068 1
= 3069 145
imp 3070 86
all 3071
imp 3072 86
imp 105 3073
imp 3067 3074
all 3075
all 3076
spec 154 2774 257
spec 3077 17 3078
spec 3061 5 3079
spec 3046 1 3080
mp 187 3081 257
mp 105 3082 257
mp 2737 3035 3083
intro 3084
intro 3085
intro 3086
gen 3087
gen 3088
gen 3089
gen 3090
mp 217 2731 3091
intro 3092
+ 182 17
+ 3094 1
= 3095 132
imp 3096 86
all 3097
imp 3098 86
= 189 3094
imp 3100 86
all 3101
imp 3102 86
+ 232 109
s 3104
+ 3105 1
+ 2744 109
= 3106 3107
imp 3108 86
all 3109
imp 3110 86
+ 3107 1
= 3112 5
imp 3113 86
all 3114
imp 3115 86
= 3106 5
imp 3117 86
all 3118
imp 3119 86
imp 3116 3120
imp 3111 3121
+ 230 124
s 3123
+ 3124 1
= 3125 17
imp 3126 86
all 3127
imp 3128 86
= 3125 5
imp 3130 86
all 3131
imp 3132 86
imp 105 3133
imp 3129 3134
all 3135
+ 2774 5
s 132
spec 122 3138 257
spec 3136 3137 3139
spec 3122 25 3140
= 3138 3137
= 188 1
imp 3143 3120
spec 107 3138 257
spec 3144 3137 3145
= 1 3094
s 125
= 183 3148
spec 11 109 257
spec 3149 5 3150
refl 3137
law 3152
subst 3147 3137 3138 3151 3153
mp 3142 3146 3154
mp 3103 3141 3155
+ 124 5
= 3112 3157
imp 3158 86
all 3159
imp 3160 86
imp 118 3161
imp 3040 3162
+ 3047 17
+ 3164 1
+ 232 5
= 3165 3166
imp 3167 86
all 3168
imp 3169 86
imp 105 3170
imp 3052 3171
all 3172
+ 3062 17
+ 3174 1
= 3175 132
imp 3176 86
all 3177
imp 3178 86
imp 105 3179
imp 3067 3180
all 3181
all 3182
spec 141 2774 257
spec 3183 17 3184
spec 3173 5 3185
spec 3163 1 3186
mp 187 3187 257
mp 105 3188 257
mp 3099 3156 3189
intro 3190
intro 3191
gen 3192
gen 3193
gen 3194
gen 3195
mp 199 3093 3196
intro 3197
+ 2774 1
= 3199 17
imp 3200 86
all 3201
imp 3202 86
spec 169 1 257
mp 163 3204 257
spec 185 1 257
+ 182 5
= 3207 1
= 1 109
= 1 130
refl 132
law 3211
subst 3210 132 17 257 3212
refl 17
law 3214
subst 3209 17 132 3213 3215
= 3207 125
= 1 17
refl 5
law 3219
subst 3218 5 164 257 3220
+ 51 1814
+ 109 164
+ 124 6
= 1 3224
= 3224 1
+ 109 200
+ 124 2982
= 3228 1
+ 51 110
+ 51 3157
= 3231 200
spec 2996 1 2997
refl 3230
law 3234
subst 3232 110 1814 3233 3235
+ 124 200
+ 51 125
= 3237 3238
+ 232 8
+ 232 1
+ 5 3241
= 3240 3242
all 3243
spec 34 109 257
spec 3244 51 3245
spec 3239 1 3246
subst 3229 3230 3222 3236 3247
= 3224 125
= 6 1
spec 15 1 257
spec 14 51 3251
+ 5 51
= 1 3253
= 3253 1
+ 1 0
s 3256
+ 5 0
s 3258
= 3259 164
add0 1
law 3261
refl 3257
law 3263
subst 3260 3256 1 3262 3264
addS 1 0
law 3266
subst 3255 3257 164 3265 3267
refl 2819
law 3269
subst 3254 2819 164 3268 3270
subst 3250 2819 200 3252 3271
refl 3223
law 3273
subst 3249 164 200 3272 3274
subst 3226 3227 3222 3248 3275
subst 3225 3223 3222 3276 3274
+ 2957 1
+ 2959 5
= 3279 1
+ 2959 1
= 3281 3238
+ 2982 1
+ 51 8
= 3283 3284
all 3285
spec 23 51 257
spec 3286 109 3287
spec 3282 1 3288
subst 3280 3230 3222 3236 3289
= 3207 13
refl 3199
law 3292
subst 3291 2774 2957 3018 3293
subst 3208 3278 3222 3290 3294
subst 3208 3222 3223 3277 3295
subst 3217 164 5 3221 3296
subst 3208 132 17 3216 3297
mp 3200 3206 3298
intro 3299
mp 187 257 3300
intro 3301
gen 3302
mp 167 3205 3303
intro 3304
dne 3305
mp 3203 257 3306
intro 3307
= 109 1
= 109 110
= 1 5
refl 1
law 3312
subst 3311 1 0 257 3313
= 1 3002
+ 17 0
add0 17
law 3317
refl 3316
law 3319
subst 3315 3316 17 3318 3320
subst 3310 0 1 3314 3321
subst 3309 25 5 257 3322
mp 37 257 3323
intro 3324
dne 3325
mp 3203 257 3326
intro 3327
mp 163 3308 3328
intro 3329
dne 3330
mp 3203 257 3331
intro 3332
gen 3333
mp 104 257 3334
intro 3335
dne 3336
intro 3337
intro 3338
gen 3339
gen 3340
mp 181 3198 3341
intro 3342
= 164 0
imp 3344 86
= 6 164
imp 3346 86
all 3347
imp 3348 86
imp 3345 3349
imp 169 3350
all 3351
= 0 0
imp 3353 86
= 0 164
imp 3355 86
all 3356
imp 3357 86
imp 3354 3358
ind 169
mp 3353 257 600
intro 3361
dne 3362
intro 3363
mp 3359 3360 3364
= 164 164
spec 3347 1 257
refl 164
law 3368
mp 3366 3367 3369
intro 3370
intro 3371
intro 3372
gen 3373
mp 3352 3365 3374
mp 170 3343 3375
intro 3376
nz 1
law 3378
+ 5 164
= 3380 3258
+ 1 6
= 3382 3256
= 6 0
imp 3383 3384
+ 1 172
= 3386 13
= 172 5
imp 3387 3388
all 3389
spec 46 164 257
spec 3390 0 3391
spec 3385 5 3392
+ 17 6
= 3394 1
+ 172 5
= 3396 1
= 1 3316
add0 5
law 3399
refl 3258
law 3401
subst 3398 3258 5 3400 3402
subst 3397 5 3258 3403 257
+ 51 13
= 1 3396
+ 51 17
+ 3407 5
= 3408 1
+ 51 18
= 3410 200
= 25 42
spec 15 5 257
spec 3412 1 3413
refl 3284
law 3415
subst 3411 8 13 3414 3416
+ 3407 1
+ 51 25
= 3418 3419
spec 3286 5 3287
spec 3420 1 3421
subst 3409 3284 3405 3417 3422
= 3396 13
= 172 1
spec 3412 51 3413
+ 17 51
= 1 3427
= 3427 1
s 3316
= 3430 164
refl 3259
law 3432
subst 3431 3258 5 3400 3433
addS 5 0
law 3435
subst 3429 3259 6 3434 3436
refl 3253
law 3438
subst 3428 3253 6 3437 3439
subst 3425 3253 2982 3426 3440
refl 7
law 3442
subst 3424 6 2982 3441 3443
subst 3397 3283 3405 3423 3444
subst 3406 7 3405 3445 3443
+ 5 200
+ 17 2982
= 3448 1
+ 17 200
= 3450 3419
spec 1808 51 1809
spec 3451 1 3452
subst 3449 3284 3405 3417 3453
= 3394 25
refl 3380
law 3456
subst 3455 164 200 3272 3457
subst 3395 3447 3405 3454 3458
subst 3395 3405 7 3446 3459
subst 3395 7 3258 3404 3460
mp 3381 3393 3461
mp 3344 3379 3462
mp 86 257 3463
intro 3464
gen 3465
mp 158 257 3466
intro 3467
dne 3468
intro 3469
gen 3470
mp 161 3377 3471
intro 3472
= 2898 143
imp 3474 86
all 3475
imp 3476 86
= 2910 1293
imp 3478 86
all 3479
imp 3480 86
+ 1538 1421
+ 1293 3482
= 3483 143
spec 3479 3482 257
+ 1279 61
+ 2414 3486
= 3487 1596
= 1 232
+ 230 17
= 1 3490
refl 3166
law 3492
subst 3491 3166 124 257 3493
refl 124
law 3495
subst 3489 124 3166 3494 3496
* 3490 5
+ 1279 3498
+ 2414 3499
* 3490 1
= 3500 3501
= 1 3157
refl 110
law 3504
subst 3503 110 17 257 3505
subst 3209 17 110 3506 3215
= 3500 1
+ 1538 251
+ 1297 3509
+ 61 3510
* 3166 110
* 3490 3157
= 1 3513
= 3513 1
+ 5 232
* 3516 1814
+ 17 230
+ 5 124
* 3518 3519
= 3520 1
+ 61 1538
+ 1297 251
+ 3522 3523
* 5 17
+ 3525 1279
+ 1410 236
+ 3526 3527
= 3528 1
+ 1538 3523
+ 61 3530
+ 1279 3527
+ 3525 3532
+ 3525 1
= 3533 3534
+ 1410 1
+ 1279 3536
+ 1410 2814
= 3537 3538
+ 251 8
+ 251 1
+ 5 3541
= 3540 3542
all 3543
spec 34 1538 257
spec 3544 1297 3545
spec 3539 251 3546
refl 3531
law 3548
subst 3535 3530 3510 3547 3549
+ 3526 1
+ 3525 2814
= 3551 3552
+ 1488 5
+ 3554 1
+ 1488 8
= 3555 3556
all 3557
spec 23 61 257
spec 3558 1538 3559
spec 3553 3523 3560
subst 3529 3531 3511 3550 3561
* 5 1814
* 232 1814
+ 3563 3564
* 17 3519
* 230 3519
+ 3566 3567
= 3568 1
+ 3522 3564
+ 3526 3567
= 3571 3551
= 3567 1
+ 1282 1293
+ 575 2414
= 3575 1
+ 1297 1293
+ 1410 2414
= 3578 3536
refl 3577
law 3580
subst 3579 1293 251 2417 3581
+ 1 2414
= 3575 3583
refl 3574
law 3585
subst 3584 1282 1297 1441 3586
subst 3576 3577 3523 3582 3587
* 230 8
+ 575 1321
= 3589 3590
* 275 8
* 275 1
+ 871 3593
= 3592 3594
all 3595
spec 71 232 257
spec 3596 1 3597
spec 3591 109 3598
subst 3573 3574 3523 3588 3599
refl 3570
law 3601
subst 3572 3564 3523 3600 3602
+ 1 3567
= 3568 3604
= 3566 1
+ 56 1538
+ 66 1279
= 3608 2815
= 67 2991
spec 63 5 257
spec 3610 1 3611
refl 3607
law 3613
subst 3609 56 61 3612 3614
* 109 8
+ 145 254
= 3616 3617
all 3618
spec 71 5 257
spec 3619 1 3620
spec 69 109 3621
subst 3606 3607 3522 3615 3622
refl 3565
law 3624
subst 3605 3563 3522 3623 3625
subst 3569 3570 3524 3603 3626
* 3518 1
+ 67 1321
= 3628 3629
spec 2009 232 2010
spec 3630 1814 3631
subst 3521 3565 3524 3627 3632
subst 3521 3524 3511 3562 3633
* 3516 110
* 3518 3157
= 3636 3628
refl 3635
law 3638
subst 3637 110 1814 3233 3639
* 1 3157
= 3513 3641
+ 230 1
+ 1 230
= 3643 3644
spec 15 232 257
spec 3645 5 3646
refl 3512
law 3648
subst 3642 3166 3516 3647 3649
subst 3515 3635 3517 3640 3650
subst 3515 3517 3511 3634 3651
subst 3514 3512 3511 3652 3649
+ 1297 1538
+ 61 3654
+ 251 3655
+ 1410 1279
+ 3525 3657
+ 236 3658
= 3659 1
+ 251 3654
+ 61 3661
+ 236 3657
+ 3525 3663
= 3664 3534
= 3663 1
+ 251 1538
+ 1297 3667
+ 236 1279
+ 1410 3669
= 3670 3536
= 665 1866
spec 15 251 257
spec 3672 1538 3673
refl 3668
law 3675
subst 3671 3667 3509 3674 3676
+ 236 3536
+ 1410 665
= 3678 3679
+ 278 8
+ 5 688
= 3681 3682
all 3683
spec 34 251 257
spec 3684 1297 3685
spec 3680 1538 3686
subst 3666 3668 3510 3677 3687
refl 3662
law 3689
subst 3665 3661 3510 3688 3690
+ 236 3534
+ 3525 665
= 3692 3693
spec 3684 61 3685
spec 3694 3654 3695
subst 3660 3662 3511 3691 3696
* 3166 1
+ 1538 3698
+ 251 3699
+ 236 3499
= 3701 665
= 3499 1
+ 61 1297
+ 1538 3704
+ 3525 1410
+ 1279 3706
= 3707 1
+ 1538 1297
+ 61 3709
+ 1279 1410
+ 3525 3711
= 3712 3534
spec 2816 1297 2817
refl 3710
law 3715
subst 3713 3709 3654 3714 3716
+ 1279 3534
= 3718 3552
spec 3544 61 3545
spec 3719 1297 3720
subst 3708 3710 3655 3717 3721
= 3499 2814
= 3498 1
* 3516 1
* 3518 5
= 3726 1
+ 56 1282
+ 66 575
= 3729 1
+ 61 1282
+ 3525 575
= 3732 3534
refl 3731
law 3734
subst 3733 1282 1297 1441 3735
+ 1 575
= 3729 3737
refl 3728
law 3739
subst 3738 56 61 3612 3740
subst 3730 3731 3704 3736 3741
spec 3630 1 3631
subst 3727 3728 3704 3742 3743
= 3498 61
refl 3698
law 3746
subst 3745 3166 3516 3647 3747
subst 3724 3725 3704 3744 3748
refl 3699
law 3750
subst 3723 3698 3704 3749 3751
subst 3703 3705 3655 3722 3752
refl 3700
law 3754
subst 3702 3699 3655 3753 3755
+ 1 3499
= 3500 3757
+ 1293 3699
refl 3759
law 3760
subst 3758 1293 251 2417 3761
subst 3508 3700 3656 3756 3762
subst 3508 3656 3511 3697 3763
subst 3508 3511 3512 3653 3764
subst 3502 110 17 3507 3765
subst 3488 3166 124 3497 3766
mp 3484 3485 3767
intro 3768
mp 3481 257 3769
intro 3770
gen 3771
mp 113 257 3772
intro 3773
dne 3774
mp 3477 257 3775
intro 3776
gen 3777
mp 128 257 3778
intro 3779
dne 3780
intro 3781
intro 3782
gen 3783
gen 3784
gen 3785
gen 3786
mp 155 3473 3787
intro 3788
+ 3104 1
= 3790 130
imp 3791 86
all 3792
imp 3793 86
+ 3123 1
= 3795 3104
imp 3796 86
all 3797
imp 3798 86
+ 3104 8
= 3800 130
spec 3797 8 257
+ 3123 18
= 3803 1814
+ 3490 1
= 3803 3805
= 3803 1
+ 109 232
+ 5 3808
+ 1 3809
+ 3166 110
+ 3490 3157
= 1 3812
= 3812 1
+ 3516 1814
+ 3518 3519
= 3816 1
+ 1 3808
+ 5 3818
spec 32 3808 1810
+ 232 1814
+ 5 3821
+ 230 3519
+ 17 3823
= 3824 25
= 3823 1
+ 1 3104
+ 5 3123
= 3828 8
spec 3645 109 3646
refl 3827
law 3831
subst 3829 3104 3808 3830 3832
+ 230 8
+ 5 3643
= 3834 3835
+ 275 8
+ 275 1
+ 5 3838
= 3837 3839
all 3840
spec 34 232 257
spec 3841 1 3842
spec 3836 109 3843
subst 3826 3827 3818 3833 3844
refl 3822
law 3846
subst 3825 3821 3818 3845 3847
+ 3518 1
+ 17 3643
= 3849 3850
spec 1826 232 1827
spec 3851 1814 3852
subst 3817 3822 3819 3848 3853
subst 3817 3819 3810 3820 3854
+ 3516 110
+ 3518 3157
= 3857 3849
refl 3856
law 3859
subst 3858 110 1814 3233 3860
+ 1 3157
= 3812 3862
refl 3811
law 3864
subst 3863 3166 3516 3647 3865
subst 3814 3856 3815 3861 3866
subst 3814 3815 3810 3855 3867
subst 3813 3811 3810 3868 3865
+ 3808 13
+ 124 230
+ 3871 962
= 3872 1
+ 1 3516
+ 109 3874
+ 5 3518
+ 124 3876
= 3877 1
+ 109 3516
+ 1 3879
+ 124 3518
+ 5 3881
= 3882 8
+ 124 25
+ 17 125
= 3884 3885
spec 3244 5 3245
spec 3886 232 3887
refl 3880
law 3889
subst 3883 3879 3809 3888 3890
+ 124 8
+ 5 125
= 3892 3893
spec 3244 1 3245
spec 3894 3516 3895
subst 3878 3880 3810 3891 3896
+ 232 13
+ 109 3898
+ 230 962
+ 124 3900
= 3901 125
= 3900 1
+ 1 3166
+ 5 3490
= 3905 8
refl 3904
law 3907
subst 3906 3166 3516 3647 3908
spec 3836 5 3843
subst 3903 3904 3874 3909 3910
refl 3899
law 3912
subst 3902 3898 3874 3911 3913
+ 3871 1
+ 124 3643
= 3915 3916
+ 3166 1
= 3918 3240
all 3919
spec 23 109 257
spec 3920 232 3921
spec 3917 13 3922
subst 3873 3899 3875 3914 3923
subst 3873 3875 3810 3897 3924
+ 3808 8
+ 3871 18
= 3927 3915
refl 3926
law 3929
subst 3928 8 13 3414 3930
+ 1 18
= 3803 3932
refl 3800
law 3934
subst 3933 3104 3808 3830 3935
subst 3807 3926 3870 3931 3936
subst 3807 3870 3810 3925 3937
subst 3807 3810 3811 3869 3938
subst 3806 110 17 3507 3939
subst 3804 3166 124 3497 3940
mp 3801 3802 3941
intro 3942
mp 3799 257 3943
intro 3944
gen 3945
mp 113 257 3946
intro 3947
dne 3948
mp 3794 257 3949
intro 3950
gen 3951
mp 128 257 3952
intro 3953
dne 3954
intro 3955
intro 3956
gen 3957
gen 3958
gen 3959
gen 3960
mp 142 3789 3961
intro 3962
= 125 17
imp 3964 86
all 3965
imp 3966 86
= 3241 109
imp 3968 86
all 3969
imp 3970 86
= 3892 17
spec 3969 8 257
+ 232 18
= 3974 1
= 3974 13
= 1 124
+ 232 17
= 1 3978
refl 3157
law 3980
subst 3979 3157 109 257 3981
refl 109
law 3983
subst 3977 109 3157 3982 3984
+ 1 3519
+ 3157 1
+ 3978 5
= 1 3988
= 3988 1
+ 3519 1
+ 17 232
+ 3992 5
= 3993 1
+ 5 2995
spec 32 124 1810
+ 17 3166
= 3997 25
+ 1 232
= 3241 3999
spec 15 124 257
spec 4000 1 4001
refl 3893
law 4003
subst 3998 125 2995 4002 4004
+ 3992 1
+ 17 3241
= 4006 4007
spec 1826 124 1827
spec 4008 1 4009
subst 3994 3893 3995 4005 4010
subst 3994 3995 3986 3996 4011
= 3988 13
spec 4000 5 4001
refl 3987
law 4015
subst 4013 3157 3519 4014 4016
subst 3990 3991 3986 4012 4017
subst 3989 3987 3986 4018 4016
+ 124 13
+ 232 962
= 4021 1
+ 5 3978
= 4023 8
refl 3862
law 4025
subst 4024 3157 3519 4014 4026
all 3836
spec 34 124 257
spec 4028 1 4029
spec 3243 5 4030
subst 4022 3862 3986 4027 4031
= 3974 3241
refl 3892
law 4034
subst 4033 8 13 3414 4035
subst 3975 4020 3986 4032 4036
subst 3975 3986 3987 4019 4037
subst 3976 3157 109 3985 4038
subst 3975 110 17 3507 4039
mp 3972 3973 4040
intro 4041
mp 3971 257 4042
intro 4043
gen 4044
mp 113 257 4045
intro 4046
dne 4047
mp 3967 257 4048
intro 4049
gen 4050
mp 113 257 4051
intro 4052
dne 4053
intro 4054
intro 4055
gen 4056
gen 4057
gen 4058
mp 123 3963 4059
intro 4060
= 3258 1
spec 103 0 257
= 3316 1
subst 4064 5 1 257 3400
mp 4062 4063 4065
intro 4066
intro 4067
gen 4068
gen 4069
mp 108 4061 4070
intro 4071
= 2819 164
spec 97 51 257
= 1 6
subst 4075 164 200 3272 3369
subst 3255 200 164 4076 3252
mp 4073 4074 4077
intro 4078
gen 4079
mp 100 4072 4080
intro 4081
spec 92 1 257
spec 3 1 257
mp 3 4083 4084
intro 4085
gen 4086
mp 95 4082 4087
intro 4088
= 3256 1
spec 87 0 257
mp 4090 4091 3262
intro 4092
gen 4093
mp 90 4089 4094
intro 4095
* 66 164
* 5 164
* 17 4098
= 4097 4099
imp 81 4100
all 4101
* 56 0
* 1 0
* 5 4104
= 4103 4105
ind 81
* 66 0
= 4108 1
* 5 0
* 17 0
= 4111 67
= 1 4110
mul0 1
law 4114
refl 4104
law 4116
subst 4113 4104 0 4115 4117
refl 4110
law 4119
subst 4112 0 4104 4118 4120
= 1 4111
mul0 5
law 4123
subst 4122 4110 0 4124 4120
subst 590 4110 4105 4121 4125
mul0 56
law 4127
subst 4109 0 4105 4126 4128
mp 4106 4107 4129
* 1495 6
= 4131 1
+ 79 66
* 1495 5
+ 4134 1495
= 4135 1
+ 80 66
* 109 66
+ 4138 1495
= 4139 1
+ 56 5
* 17 4141
+ 66 17
* 109 4143
= 4144 254
* 17 6
= 1 4146
mulS 5 1
law 4148
refl 4098
law 4150
subst 4147 4098 4141 4149 4151
refl 4142
law 4153
subst 4145 4141 4098 4152 4154
= 1 4144
+ 66 1
* 109 4157
+ 4138 254
= 4158 4159
* 124 8
+ 239 1421
= 4161 4162
all 4163
spec 71 17 257
spec 4164 56 4165
spec 4160 5 4166
subst 4156 4142 4137 4167 4154
subst 4140 4142 4099 4155 4168
+ 1 1495
= 4135 4170
refl 4133
law 4172
subst 4171 79 80 257 4173
subst 4136 4137 4099 4169 4174
mulS 66 1
law 4176
subst 4132 4133 4099 4175 4177
intro 4178
gen 4179
mp 4102 4130 4180
gen 4181
gen 4182
mp 84 4096 4183
intro 4184
* 259 5
= 4186 1
* 1 18
* 5 259
= 4189 1
+ 2991 61
+ 1538 3525
= 4192 1
+ 67 61
+ 145 3525
+ 145 1
= 4195 4196
spec 63 1 257
spec 62 5 4198
refl 4194
law 4200
subst 4197 61 56 4199 4201
+ 1 3525
= 4192 4203
spec 62 17 4198
refl 4191
law 4206
subst 4204 2991 67 4205 4207
subst 4193 4194 74 4202 4208
* 5 110
+ 1538 56
= 4210 4211
spec 71 1 257
spec 70 17 4213
spec 4212 5 4214
subst 4190 4191 74 4209 4215
* 259 1
* 1 259
= 4217 4218
spec 63 18 257
spec 4219 1 4220
subst 4187 4188 74 4216 4221
gen 4222
gen 4223
gen 4224
mp 78 4185 4225
intro 4226
* 17 3380
* 17 164
+ 66 4229
= 4228 4230
imp 69 4231
all 4232
* 5 3256
+ 56 4110
= 4234 4235
ind 69
* 17 3258
= 4238 1
= 66 1
+ 56 0
+ 66 0
= 4242 4157
refl 4241
law 4244
subst 4243 0 4110 4125 4245
= 1 4242
add0 56
law 4248
subst 4247 4241 56 4249 4245
subst 4240 4241 4235 4246 4250
= 4238 67
refl 4234
law 4253
subst 4252 3256 1 3262 4254
subst 4239 56 4235 4251 4255
mp 4236 4237 4256
* 109 3394
= 4258 1
* 17 9
s 18
* 109 4261
= 4262 1
+ 65 17
* 109 18
+ 4265 109
= 4266 1
+ 68 17
+ 1495 145
+ 4269 109
= 4270 1
+ 67 17
+ 66 4272
+ 145 109
+ 1495 4274
+ 1495 1
= 4275 4276
* 109 6
= 1 4278
mulS 17 1
law 4280
refl 4229
law 4282
subst 4279 4229 4272 4281 4283
refl 4273
law 4285
subst 4277 4272 4229 4284 4286
+ 4269 1
+ 1495 4196
= 4288 4289
+ 249 5
+ 4291 1
+ 249 8
= 4292 4293
all 4294
spec 23 66 257
spec 4295 67 4296
spec 4290 17 4297
subst 4271 4273 4230 4287 4298
= 4266 1814
refl 4264
law 4301
subst 4300 65 68 257 4302
subst 4267 4268 4230 4299 4303
mulS 17 8
law 4305
subst 4263 4264 4230 4304 4306
= 4258 254
addS 5 1
law 4309
refl 4228
law 4311
subst 4308 3380 9 4310 4312
subst 4259 4260 4230 4307 4313
intro 4314
gen 4315
mp 4233 4257 4316
gen 4317
gen 4318
mp 72 4227 4319
intro 4320
* 164 5
= 4098 4322
imp 62 4323
all 4324
= 4104 48
ind 62
= 4110 1
* 0 5
= 1 4329
spec 49 1 257
refl 48
law 4332
subst 4330 48 0 4331 4333
subst 4328 0 48 4334 4115
mp 4326 4327 4335
= 4146 1
= 4143 1
+ 61 5
* 6 17
= 1 4340
spec 59 1 257
spec 58 5 4342
refl 4322
law 4344
subst 4341 4322 4339 4343 4345
= 4143 42
refl 4141
law 4348
subst 4347 56 61 257 4349
subst 4338 4339 4322 4346 4350
subst 4337 4141 4322 4351 4149
intro 4352
gen 4353
mp 4325 4336 4354
gen 4355
mp 64 4321 4356
intro 4357
* 6 164
+ 4098 164
= 4359 4360
imp 58 4361
all 4362
* 164 0
+ 4104 0
= 4364 4365
ind 58
* 6 0
= 4368 1
+ 4110 0
= 1 4370
add0 4104
law 4372
refl 4365
law 4374
subst 4371 4365 4104 4373 4375
subst 590 4104 4365 4376 4118
mul0 164
law 4378
subst 4369 0 4365 4377 4379
mp 4366 4367 4380
* 172 6
= 4382 1
+ 55 6
* 172 5
+ 4385 172
= 4386 1
+ 57 6
+ 66 5
+ 4389 172
= 4390 1
+ 57 5
s 4392
+ 4389 17
s 4394
= 4395 1
+ 4141 1
s 4397
+ 4143 5
s 4399
= 4400 1
+ 4141 164
+ 4143 6
= 4403 3382
refl 4402
law 4405
subst 4404 4141 4098 4152 4406
= 1 4403
addS 4141 1
law 4409
subst 4408 4402 4398 4410 4406
subst 4401 4402 4360 4407 4411
= 4395 164
+ 4389 1
+ 4157 5
= 4414 4415
+ 1495 5
+ 4417 1
+ 4276 5
= 4418 4419
all 4420
spec 29 56 257
spec 4421 1 4422
spec 4416 5 4423
refl 4393
law 4425
subst 4413 4392 4397 4424 4426
subst 4396 4398 4360 4412 4427
addS 57 5
law 4429
subst 4391 4393 4360 4428 4430
= 4386 3386
refl 4384
law 4433
subst 4432 55 57 257 4434
subst 4387 4388 4360 4431 4435
mulS 6 1
law 4437
subst 4383 4384 4360 4436 4438
intro 4439
gen 4440
mp 4363 4381 4441
gen 4442
mp 60 4358 4443
intro 4444
* 51 164
= 4446 164
imp 53 4447
all 4448
* 51 0
= 4450 0
ind 53
mul0 51
law 4453
mp 4451 4452 4454
* 51 6
= 4456 1
+ 52 51
+ 2962 51
= 4459 1
+ 52 0
s 4461
+ 2962 0
s 4463
= 4464 1
s 52
s 2962
= 4467 164
refl 4466
law 4469
subst 4468 52 1 257 4470
= 4464 164
add0 52
law 4473
refl 4462
law 4475
subst 4472 4461 52 4474 4476
subst 4465 4466 164 4471 4477
addS 52 0
law 4479
subst 4460 4462 164 4478 4480
mulS 51 1
law 4482
subst 4457 4458 164 4481 4483
intro 4484
gen 4485
mp 4449 4455 4486
mp 54 4445 4487
intro 4488
* 0 164
= 4490 0
imp 49 4491
all 4492
* 0 0
= 4494 0
ind 49
mul0 0
law 4497
mp 4495 4496 4498
* 0 6
= 4500 1
+ 48 0
+ 4329 0
= 4503 1
add0 48
law 4505
subst 4504 48 0 257 4506
mulS 0 1
law 4508
subst 4501 4502 0 4507 4509
intro 4510
gen 4511
mp 4493 4499 4512
mp 50 4489 4513
intro 4514
= 110 25
= 109 17
imp 4516 4517
= 125 8
= 124 5
imp 4519 4520
all 4521
spec 40 17 257
spec 4522 5 4523
spec 4518 1 4524
= 132 1
+ 5 109
= 4527 1
spec 14 5 3251
subst 4528 13 8 4529 257
subst 4526 42 8 4530 1817
mp 36 4525 4531
intro 4532
gen 4533
gen 4534
gen 4535
mp 47 4515 4536
intro 4537
+ 17 164
= 4539 3380
imp 4540 37
imp 38 4541
all 4542
= 3258 3256
imp 4544 101
ind 38
= 17 1
subst 4064 3256 1 3262 257
subst 4547 3258 1 4548 3403
intro 4549
mp 4545 4546 4550
s 25
= 4552 9
inj 25 8
law 4554
= 3138 1
+ 109 6
= 4557 1
subst 4558 3380 9 4310 257
= 1 4557
addS 17 1
law 4561
refl 4539
law 4563
subst 4560 4539 4552 4562 4564
subst 4556 4539 9 4559 4565
mp 4553 4555 4566
mp 36 257 4567
intro 4568
intro 4569
gen 4570
mp 4543 4551 4571
gen 4572
gen 4573
mp 41 4538 4574
intro 4575
+ 109 18
= 4577 1
subst 1800 1801 31 1829 1836
= 1 260
+ 259 1
+ 109 25
= 4581 4582
= 3987 3892
all 4584
spec 23 17 257
spec 4585 5 4586
spec 4583 1 4587
subst 4580 19 20 4588 1835
subst 4578 19 31 4579 4589
gen 4590
gen 4591
gen 4592
mp 35 4576 4593
intro 4594
+ 17 13
+ 132 17
= 1 4597
spec 4585 1 4586
spec 1825 5 4599
refl 26
law 4601
subst 4598 26 4596 4600 4602
= 4577 110
refl 20
law 4605
subst 4604 8 13 3414 4606
subst 4578 4596 26 4603 4607
subst 1800 20 26 4608 4588
gen 4609
gen 4610
gen 4611
mp 30 4595 4612
intro 4613
+ 18 164
+ 17 3380
= 4615 4616
imp 21 4617
all 4618
+ 8 0
+ 5 3256
= 4620 4621
ind 21
+ 18 0
= 4624 1
= 18 25
= 1 3258
refl 3256
law 4628
subst 4627 3256 1 3262 4629
refl 8
law 4631
subst 4626 1 3256 4630 4632
add0 8
law 4634
subst 4625 8 4621 4633 4635
mp 4622 4623 4636
+ 259 6
= 4638 1
s 19
s 260
= 4641 1
s 20
s 4577
= 4644 1
+ 17 9
+ 109 4261
= 4647 110
= 1 3394
subst 4649 3380 9 4310 3457
refl 4646
law 4651
subst 4648 9 3380 4650 4652
= 1 4647
addS 17 8
law 4655
subst 4654 4646 4643 4656 4652
subst 4645 4646 4616 4653 4657
= 4641 164
refl 4640
law 4660
subst 4659 19 20 257 4661
subst 4642 4643 4616 4658 4662
addS 18 1
law 4664
subst 4639 4640 4616 4663 4665
intro 4666
gen 4667
mp 4619 4637 4668
gen 4669
gen 4670
mp 24 4614 4671
intro 4672
+ 164 5
= 3380 4674
imp 14 4675
all 4676
= 3256 2
ind 14
+ 0 5
= 1 4680
refl 2
law 4682
subst 4681 2 1 4084 4683
subst 4062 1 2 4684 3262
mp 4678 4679 4685
= 4261 1
s 13
+ 6 17
= 1 4689
spec 11 1 257
spec 10 5 4691
refl 4674
law 4693
subst 4690 4674 4688 4692 4694
= 4261 164
refl 9
law 4697
subst 4696 8 13 257 4698
subst 4687 4688 4674 4695 4699
subst 3395 9 4674 4700 4310
intro 4701
gen 4702
mp 4677 4686 4703
gen 4704
mp 16 4673 4705
intro 4706
+ 6 164
s 3380
= 4708 4709
imp 10 4710
all 4711
+ 164 0
= 4713 3257
ind 10
+ 6 0
= 4716 1
subst 3346 1 3256 4630 3369
add0 164
law 4719
subst 4717 164 3257 4718 4720
mp 4714 4715 4721
+ 172 6
= 4723 1
s 7
s 3396
= 4726 1
s 9
s 4261
= 4729 164
refl 4728
law 4731
subst 4730 9 3380 4650 4732
= 4726 164
refl 4725
law 4735
subst 4734 7 9 257 4736
subst 4727 4728 4709 4733 4737
addS 6 1
law 4739
subst 4724 4725 4709 4738 4740
intro 4741
gen 4742
mp 4712 4722 4743
gen 4744
mp 12 4707 4745
intro 4746
+ 0 164
= 4748 164
imp 3 4749
all 4750
+ 0 0
= 4752 0
ind 3
add0 0
law 4755
mp 4753 4754 4756
+ 0 6
= 4758 1
s 2
s 4680
= 4761 164
refl 4760
law 4763
subst 4762 2 1 257 4764
addS 0 1
law 4766
subst 4759 4760 164 4765 4767
intro 4768
gen 4769
mp 4751 4757 4770
mp 4 4747 4771"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, ((((((n1 * n2) + (n2 * n0)) + (n0 * n1)) + n6) = ((n0 * n1) * n2)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n0 * n3)) + n6) = ((n3 + n4) + n5)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n1 * n4)) + n6) = ((n3 + n4) + n5)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (n2 * n5)) + n6) = ((n3 + n4) + n5)) → False)) → False) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → ((∃ n6 : Nat, (((((n1 * n2) + (n2 * n0)) + (n0 * n1)) + n6) = ((n0 * n1) * n2))) → ((∃ n6 : Nat, (((Nat.succ (n0 * n3)) + n6) = ((n3 + n4) + n5))) → ((∃ n6 : Nat, (((Nat.succ (n1 * n4)) + n6) = ((n3 + n4) + n5))) → ((∃ n6 : Nat, (((Nat.succ (n2 * n5)) + n6) = ((n3 + n4) + n5))) → False))))))))))))) :=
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
